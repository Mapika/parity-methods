"""Independent exact checks for the transition construction.

Messages are pairs of Gaussian integers. No tangent, logarithm, target
coefficient or parity expansion from the compiler enters the contraction.
The only input to tree_message is an ordinary unweighted binary tree plus t.
"""

from collections import defaultdict
from fractions import Fraction as F
import math


def mul(x, y):
    a, b = x
    c, d = y
    return a * c - b * d, a * d + b * c


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def tree_message(
    rows, columns, t, root=0, width=None, ports=0, odd_degree=None, central=None
):
    """Condition the root bit to zero and one. Omit a common denominator."""
    adjacency = [[] for _ in range(columns + len(rows))]
    for node, row in enumerate(rows, columns):
        assert len(row) == len(set(row)) and len(row) >= 2
        if width is not None:
            assert len(row) <= width
        for bit in row:
            assert 0 <= bit < columns
            adjacency[bit].append(node)
            adjacency[node].append(bit)
    for i in range(columns):
        cap = odd_degree if odd_degree is not None and i == root else 3
        if central is not None and i == central[0]:
            cap = central[1]
        assert len(adjacency[i]) + (i < ports) <= cap
    for i in range(1, ports):
        assert any(
            len(adjacency[k]) == 2 and i - 1 in adjacency[k] for k in adjacency[i]
        )
    order = [root]
    parents = [-2] * len(adjacency)
    parents[root] = -1
    for node in order:
        for j in adjacency[node]:
            if j != parents[node]:
                assert parents[j] == -2, "cycle in emitted tree"
                parents[j] = node
                order.append(j)
    assert len(order) == len(adjacency)
    messages = {}
    # Real and imaginary components are kept even when only one can occur.
    for node in reversed(order):
        if node < columns:
            x, y = (t.denominator, 0), (0, t.numerator)
            even, odd = {0}, {1}
            for child in adjacency[node]:
                if child == parents[node]:
                    continue
                a, b, e, o = messages.pop(child)
                x, y = mul(x, a), mul(y, b)
                even = {k ^ bval for k in even for bval in e}
                odd = {k ^ bval for k in odd for bval in o}
        else:
            x, y = (1, 0), (0, 0)
            even, odd = {0}, set()
            for child in adjacency[node]:
                if child == parents[node]:
                    continue
                a, b, e, o = messages.pop(child)
                x, y = add(mul(x, a), mul(y, b)), add(mul(x, b), mul(y, a))
                even, odd = (
                    {k ^ bval for k in even for bval in e}
                    | {k ^ bval for k in odd for bval in o},
                    {k ^ bval for k in even for bval in o}
                    | {k ^ bval for k in odd for bval in e},
                )
        messages[node] = x, y, even, odd
    first, second, even, odd = messages[root]
    if odd_degree is not None:
        assert even == {0} and odd == {1} and first[1] == second[0] == 0
        return first[0], second[1]
    assert even == odd == {0}, "there is a word of odd weight"
    assert first[1] == second[1] == 0
    return first[0], second[0]


def linear_forms(rows, size):
    """Triangular elimination, with one parameter per free logical bit."""
    pivots = {}
    for row in rows:
        mask = sum(1 << j for j in row)
        while mask:
            i = mask.bit_length() - 1
            if i not in pivots:
                pivots[i] = mask ^ (1 << i)
                break
            mask ^= (1 << i) | pivots[i]
    forms = []
    for i in range(size):
        if i not in pivots:
            forms.append(1 << i)
            continue
        x, code = pivots[i], 0
        while x:
            code ^= forms[(x & -x).bit_length() - 1]
            x &= x - 1
        forms.append(code)
    return forms, size - len(pivots)


def sum_products(forms, weights):
    """Sum the products of the assigned integer pairs by variable elimination."""
    factors = []
    for form, (x, y) in zip(forms, weights, strict=True):
        support = frozenset(i for i in range(form.bit_length()) if form >> i & 1)
        table = {0: x}
        for i in support:
            table.update(
                {key | (1 << i): y if key.bit_count() % 2 == 0 else x for key in table}
            )
        factors.append((support, form, table))
    while True:
        neighbours = defaultdict(set)
        for scope, _, _ in factors:
            for i in scope:
                neighbours[i].update(scope)
        if not neighbours:
            return math.prod(table[0] for _, _, table in factors)
        eliminate = min(neighbours, key=lambda i: (len(neighbours[i]), i))
        batch = [(m, t) for s, m, t in factors if eliminate in s]
        factors = [(s, m, t) for s, m, t in factors if eliminate not in s]
        scope = frozenset(neighbours[eliminate] - {eliminate})
        mask = sum(1 << j for j in scope)
        out = {}
        x = mask
        while True:
            out[x] = sum(
                math.prod(tbl[(x | flag) & m] for m, tbl in batch)
                for flag in (0, 1 << eliminate)
            )
            if x == 0:
                break
            x = (x - 1) & mask
        factors.append((scope, mask, out))


def exact_expansion(matrix, outer_count, t, width):
    """Recover the logical graph and sum a *fully expanded* small example."""
    edges = matrix.rows[: len(matrix.rows) - outer_count]
    graph = [[] for _ in range(matrix.columns)]
    for row in edges:
        for j in row[1:]:
            graph[j].append(row[0])
            graph[row[0]].append(j)
    label, pos = {}, {}
    lengths = []
    for node in range(len(graph)):
        if node in label:
            continue
        order = [node]
        label[node] = len(lengths)
        for local, i in enumerate(order):
            pos[i] = local
            for j in graph[i]:
                if j not in label:
                    label[j] = len(lengths)
                    order.append(j)
        lengths.append(len(order))
    blocks = [[] for _ in lengths]
    for row in edges:
        blocks[label[row[0]]].append([pos[j] for j in row])
    outer = matrix.rows[len(edges) :]
    row_bound, column_bound = matrix.degrees()
    assert row_bound <= width and column_bound <= 3
    assert all(len(set(row)) == len(row) >= 2 for row in outer)
    # Every port must have the same value as its root. This is checked
    # directly on the emitted width-two equalities.
    pairs = [set() for _ in range(matrix.columns)]
    for row in edges:
        if len(row) == 2:
            a, b = row
            pairs[a].add(b)
            pairs[b].add(a)
    linked = {j for j in label if pos[j] == 0}
    queue = list(linked)
    for j in queue:
        for v in pairs[j]:
            if v not in linked:
                linked.add(v)
                queue.append(v)
    assert all(j in linked for row in outer for j in row)
    roots = [
        tree_message(block, length, t, width=width)
        for block, length in zip(blocks, lengths)
    ]
    assert all(x > 0 for x, _ in roots)
    forms, _ = linear_forms([[label[j] for j in row] for row in outer], len(roots))
    return F(sum_products(forms, roots), math.prod(x for x, _ in roots))


def normalized_interval(plan, message):
    """Dyadically round *measured* rational ratios, bounding total error."""
    logical = plan.logical
    grid = 1 << (logical.precision + 64)
    weights, lower, upper = [], [], []
    for chain in plan.chains:
        x, y = message[chain]
        assert x > 0
        lo, rem = divmod(abs(y) * grid, x)
        weights.append((grid, lo if y >= 0 else -lo))
        lower.append((grid, lo))
        upper.append((grid, lo + int(rem != 0)))
    forms, _ = linear_forms(logical.rows, len(weights))
    center = sum_products(forms, weights)
    # For every assignment its absolute product is between the products
    # of the low and high magnitudes. Sum those widths without signs.
    radius = sum_products(forms, upper) - sum_products(forms, lower)
    denominator = grid ** len(weights) * logical.scale
    return (center - radius) / denominator, (center + radius) / denominator


def sphere(planar):
    """Count faces from the supplied cyclic orders and check Euler's formula.

    For isolated vertices use one face. The rotation test is per connected
    component, so edges and faces of different components never interfere.
    """
    size = len(planar.weights)
    adjacency = [[] for _ in range(size + len(planar.rows))]
    for j, row in enumerate(planar.rows, size):
        assert len(row) == len(set(row))
        for i in row:
            adjacency[i].append(j)
            adjacency[j].append(i)
    for i in planar.reverse_bits:
        adjacency[i].reverse()
    for j in planar.reverse_rows:
        adjacency[size + j].reverse()
    assert all(len(row) <= 3 for row in adjacency)

    count = 0
    visited = set()
    for start in range(len(adjacency)):
        if start in visited:
            continue
        visited.add(start)
        count += 1
        part = [start]
        for x in part:
            for y in adjacency[x]:
                if y not in visited:
                    part.append(y)
                    visited.add(y)
        unseen = {(u, v) for u in part for v in adjacency[u]}
        edges = len(unseen) // 2
        faces = int(not unseen)
        while unseen:
            first = unseen.pop()
            u, v = first
            while True:
                neighbours = adjacency[v]
                w = neighbours[(neighbours.index(u) + 1) % len(neighbours)]
                if (v, w) == first:
                    break
                unseen.remove((v, w))
                u, v = v, w
            faces += 1
        assert len(part) - edges + faces == 2, (len(part), edges, faces)
    return count


def streamed(plan):
    """Read the entire check stream, verifying every port and each tree.

    Match identical rooted trees by equality of the full incidence lists
    after subtracting their global offset. Contract each used type once.
    """
    from collections import Counter

    rows = iter(plan.rows())
    offset = 0
    degrees = Counter(j for row in plan.logical.rows for j in row)
    blocks, message = {}, {}
    ports = {}
    for i, chain in enumerate(plan.chains):
        for j in range(degrees[i]):
            index = offset + j * plan.spacing
            assert index < offset + chain.size and index not in ports
            ports[index] = i
        if chain not in blocks:
            block = [[j - offset for j in next(rows)] for _ in range(chain.checks)]
            count = 1 + (degrees[i] - 1) * plan.spacing if degrees[i] else 0
            x, y = tree_message(block, chain.size, plan.amp.t, width=3, ports=count)
            assert x > 0 and F(y, x) == chain.effective
            message[chain] = x, y
            blocks[chain] = (block, degrees[i])
        else:
            block, degree = blocks[chain]
            assert degree == degrees[i]
            for template in block:
                assert next(rows) == [offset + j for j in template]
        offset += chain.size
    assert offset == plan.columns
    for target in plan.logical.rows:
        row = next(rows)
        assert [ports.pop(k) for k in row] == target
    assert not ports and next(rows, None) is None
    return normalized_interval(plan, message)
