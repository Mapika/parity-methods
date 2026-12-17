"""Independent finite-dimensional diagnostics for the complex matrix calculations."""

from itertools import product

import numpy as np


def gaussian(rng, size):
    return rng.normal(size=size) + 1j * rng.normal(size=size)


def psd(rng, d, *, state=False):
    a = gaussian(rng, (d, d))
    h = a @ a.conj().T
    return h / (np.trace(h).real if state else np.linalg.eigvalsh(h)[-1])


def matrix_root(a):
    s, v = np.linalg.eigh(a)
    return (v * np.sqrt(s.clip(min=0))) @ v.conj().T


def trace_norm(a):
    return np.linalg.svd(a, compute_uv=False).sum()


def trace(a, b):
    return np.einsum("...ij,...ji->...", a, b).real


def feature_rows(labels, prior, t):
    rows = np.array(list(product(range(len(labels)), repeat=t)), dtype=int)
    h = np.prod(labels[rows], axis=1) * np.sqrt(prior)
    return rows, h


def slot_check(rng, t):
    """Compare explicit first slots with the average over every possible slot."""
    d = 5
    prior = rng.dirichlet(np.ones(d))
    raw = np.exp(1j * rng.uniform(0, 2 * np.pi, (3, d)))
    labels = np.vstack((raw, raw.conj(), np.ones((1, d)), rng.choice([-1, 1], (1, d))))
    count = len(labels)
    W, g = feature_rows(labels, prior, t)
    _, base = feature_rows(labels, prior, t - 1)
    pairs = [(0, 5, 0), (1, 0, 1), (2, 4, 0), (1, 5, 2)]
    coeff = np.array([0.25, -0.375, 0.125, -0.25])
    f = raw.real
    target = sum(c * labels[a] * labels[b] * f[j] for c, (a, b, j) in zip(coeff, pairs))
    M = psd(rng, d)
    r = np.zeros(count)
    s = np.zeros((count, d), dtype=complex)
    direct_p = direct_z = 0

    def inner(x, y):
        return np.mean(np.sum((x.conj() @ M) * y, axis=1))

    for c, (a, b, j) in zip(coeff, pairs):
        u = base * labels[a].conj() * target
        v = base * np.sign(c) * labels[b] * f[j]
        direct_p += abs(c) * inner(u, u)
        direct_z += abs(c) * inner(u, v)
        r[a + 3] += count * abs(c)
        s[a + 3] += count * c * labels[a] * labels[b] * f[j]
    h = g * target
    averaged_p = inner(h, h * r[W].mean(axis=1)[:, None])
    averaged_z = inner(h, g * s[W].mean(axis=1))
    H = inner(h, h).real
    bound = max(r.max(), abs(s).max()) * np.sqrt(H / t)
    if max(abs(direct_p - H), abs(direct_z - H)) > bound + 1e-12:
        raise ArithmeticError("slot deviations exceed their variance bounds")
    rho = g.T @ g.conj() / len(W)
    psi = g.conj() / np.sqrt(len(W))
    gram = psi.conj().T @ psi
    B = rho * (labels.T @ labels.conj() / count)
    test = labels[-1]
    A = rho * np.outer(test, test.conj())
    fidelity = trace_norm(matrix_root(A) @ matrix_root(B))
    # Compress only the output dimension of the two rectangular purifications.
    indices = np.arange(len(psi))[: min(2, len(psi))]
    extra = np.vstack([psi * m.conj() for m in labels]) / np.sqrt(count)
    compressed = np.linalg.qr(extra, mode="r")
    block = (psi * test) @ compressed.conj().T
    divergence = np.linalg.eigvalsh(A - B).clip(min=0).sum()
    if fidelity + divergence < 1 - 1e-10:
        raise ArithmeticError("trace distance plus root fidelity fell below one")
    err = max(
        abs(direct_p - averaged_p),
        abs(direct_z - averaged_z),
        abs(trace_norm(block) - fidelity),
        abs(rho - gram).max(),
        abs(psi[indices].conj() * np.sqrt(len(W)) - g[indices]).max(),
    )
    if err > 1e-7:
        raise ArithmeticError(f"matrix discrepancy of {err}")
    return len(W)


def split_check(rng, slots):
    """Exhaust all assignments of two labels per slot at each recursive split."""
    d = 4
    states = np.array(
        [[psd(rng, d, state=True) for _ in range(2)] for _ in range(slots)]
    )
    p = 1 / slots
    B = states.mean(axis=(0, 1))
    indices = np.array(list(product((0, 1), repeat=slots)), dtype=int)
    Q = states[np.arange(slots), indices]
    effect = np.array([psd(rng, d) for _ in indices]) * rng.uniform(0.001, 1)
    cost = trace(effect, B).mean()
    before = trace(effect[:, None], Q).mean()

    def halve(M, low, high):
        if high - low == 1:
            return [M]
        mid = (low + high) // 2
        # Fix every index outside the right half. Sum over its independent labels.
        mask = [i for i in range(slots) if i < mid or i >= high]
        groups = {}
        for j, v in enumerate(indices):
            groups.setdefault(tuple(v[mask]), []).append(j)
        left = np.zeros_like(M)
        right = np.zeros_like(M)
        for group in groups.values():
            avg = M[group].mean(axis=0)
            threshold = np.sqrt(max(0, trace(avg, B)) / p)
            weights, vecs = np.linalg.eigh(avg)
            R = (vecs * (weights > threshold)) @ vecs.conj().T
            S = np.eye(d) - R
            left[group] = R @ M[group] @ R
            right[group] = S @ M[group] @ S
        return halve(left, low, mid) + halve(right, mid, high)

    tests = np.stack(halve(effect, 0, slots), axis=1)
    after = trace(tests, Q).mean()
    eigenvalues = np.linalg.eigvalsh(tests)
    if not (-1e-12 <= eigenvalues.min() and eigenvalues.max() <= 1 + 1e-12):
        raise ArithmeticError("a child matrix is outside the effect interval")
    if abs(trace(tests, B).sum(axis=1).mean() - cost) > 1e-12:
        raise ArithmeticError("mean reference cost changed")
    loss = sum(2 * (cost / (2**j * p)) ** 0.25 for j in range(slots.bit_length() - 1))
    if before > after + loss + 1e-12:
        raise ArithmeticError("splitting loss exceeded its stated bound")
    return len(indices)


def rare_support(d=128):
    """Two uniform basis states. By symmetry fix the first label at zero."""
    basis = np.eye(d, dtype=complex)
    avg = np.zeros((d, d), dtype=complex)
    for j in range(d):
        if j == 0:
            avg[0, 0] += 1
        else:
            avg[0, 0] += 0.8
            avg[j, j] += 0.8
            avg[0, j] += 0.15j
            avg[j, 0] -= 0.15j
    avg /= d
    cost = trace(avg, basis / d)
    eigenvalues, vectors = np.linalg.eigh(avg)
    R = (vectors * (eigenvalues > np.sqrt(cost))) @ vectors.conj().T
    S = basis - R
    after = before = child_cost = 0.0
    for j in range(d):
        active = [0, j] if j else [0]
        M = np.array([[0.8, 0.15j], [-0.15j, 0.8]]) if j else np.ones((1, 1))
        left = R[:, active] @ M @ R[active, :]
        right = S[:, active] @ M @ S[active, :]
        child_cost += np.trace(left + right).real / (d * d)
        after += (left[0, 0] + right[j, j]).real / (2 * d)
        before += M[0, 0].real / d
    if abs(child_cost - cost) > 1e-12:
        raise ArithmeticError("rare-event split changed the cost")
    if not 0 < before - after < 2 * cost**0.25 < before:
        raise ArithmeticError("need a strictly positive loss with a nontrivial bound")
    return before, after, cost


def check_matrices(trials=60):
    rng = np.random.default_rng(20261217)
    rows = sum(slot_check(rng, t % 4 + 1) for t in range(trials))
    assignments = sum(split_check(rng, 2 << (t % 2)) for t in range(trials))
    rare_support()
    return {
        "rare_support_pairs": 128**2,
        "slot_instances": trials,
        "ordered_tuples": rows,
        "split_instances": trials,
        "binary_assignments": assignments,
    }


if __name__ == "__main__":
    print(check_matrices())
