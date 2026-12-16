"""Reduce a Boolean circuit gap to the sign of a uniform imaginary enumerator.

All arguments and output matrices are finite. The default CLI prints the
size of the construction before the matrix is expanded. Example input:
{"variables": 2, "clauses": [[1, -2], [2]]}. Literals are signed, one-based
indices. The output parity checks use zero-based column numbers.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
import json
from pathlib import Path
import sys

from gadgets import Matrix, amplify, synthesize


@dataclass(frozen=True)
class Relation:
    inputs: tuple
    # table[x] corresponds to the assignment with input i at bit i of x.
    table: tuple

    def holds(self, assignment):
        idx = sum(((assignment >> j) & 1) << i for i, j in enumerate(self.inputs))
        return self.table[idx]


class Circuit:
    """Bit zero is the sign bit. The count is positive paths minus negative paths."""

    def __init__(self, variables):
        self.variables = variables
        self.constraints = []

    def require(self, inputs, predicate):
        ids = tuple(dict.fromkeys(inputs))
        if len(ids) > 3 or any(not 0 <= j < self.variables for j in ids):
            raise ValueError("the relation needs at most three existing variables")
        positions = [ids.index(j) for j in inputs]
        table = tuple(
            int(bool(predicate(*((x >> i) & 1 for i in positions))))
            for x in range(1 << len(ids))
        )
        self.constraints.append(Relation(ids, table))

    def gate(self, inputs, f):
        output = self.variables
        self.variables += 1
        self.require((*inputs, output), lambda *x: x[-1] == f(*x[:-1]))
        return output


def gap_circuit(data, threshold):
    """Gap 2 * (# satisfying assignments - threshold) - 1."""
    if not isinstance(data, dict) or set(data) != {"variables", "clauses"}:
        raise ValueError("a CNF requires variables and clauses")
    n, clauses = data["variables"], data["clauses"]
    if type(n) is not int or n < 0 or not isinstance(clauses, list):
        raise ValueError("invalid CNF size or clause list")
    if type(threshold) is not int or not 0 <= threshold <= 2**n:
        raise ValueError("threshold must be between zero and 2^variables")

    # n+2 input bits and one sign bit. Both branches share every gate,
    # including the comparator, so every input has a unique extension.
    circuit = Circuit(n + 3)
    cache = {}

    def neg(j):
        if j not in cache:
            cache[j] = circuit.gate((j,), lambda x: 1 - x)
        return cache[j]

    def reduce(terms, conjunction):
        if not terms:
            return circuit.gate((), lambda: int(conjunction))
        x = terms[0]
        op = (lambda a, b: a & b) if conjunction else (lambda a, b: a | b)
        for y in terms[1:]:
            x = circuit.gate((x, y), op)
        return x

    checks = []
    for clause in clauses:
        if not isinstance(clause, list) or any(
            type(j) is not int or not 1 <= abs(j) <= n for j in clause
        ):
            raise ValueError("invalid clause or out-of-range literal")
        checks.append(reduce([j if j > 0 else neg(-j) for j in clause], False))
    positive = reduce([*checks, neg(n + 2)], True)
    cutoff = 2 * threshold + 1
    less = neg(1)  # cutoff is odd
    for bit in range(1, n + 2):
        less = reduce([neg(bit + 1), less], not (cutoff >> bit & 1))
    circuit.require((0, positive, less), lambda b, plus, minus: minus if b else plus)
    return circuit


def terms(table):
    """Return all nonzero parity exponents for -8 * flag * predicate."""
    size = len(table)
    if size not in (1, 2, 4, 8):
        raise ValueError("the truth table must have arity at most three")
    for subset in range(1, 2 * size):
        total = sum(
            val * (-1) ** ((subset & (x + size)).bit_count())
            for x, val in enumerate(table)
        )
        if total:
            yield subset, total * (8 // size)


def precision_bits(free, count, scale):
    # The ideal weight of a full word has modulus <= 1, even if some
    # individual factors exceed 1. Its total possible loss is count * 2^-B.
    return free + 6 + (count * scale.denominator // scale.numerator).bit_length()


class Logical:
    """A width-three binary linear system with nonzero signed dyadic weights."""

    def __init__(self, circuit):
        g = len(circuit.constraints)
        self.variables = circuit.variables
        self.gates = g
        self.weights = [F(-1)] + [F(1)] * (circuit.variables - 1) + [F(-1)] * g
        self.rows = []
        for offset, relation in enumerate(circuit.constraints):
            inputs = (*relation.inputs, circuit.variables + offset)
            for subset, exponent in terms(relation.table):
                support = [j for i, j in enumerate(inputs) if subset >> i & 1]
                while len(support) > 2:
                    first, second = support.pop(), support.pop()
                    self.rows.append([first, second, len(self.weights)])
                    support.append(len(self.weights))
                    self.weights.append(F(1))
                self.rows.append([*support, len(self.weights)])
                self.weights.append(F(2) ** exponent)

        self.scale = F(255, 256) ** g
        self.free = circuit.variables + g
        self.precision = precision_bits(self.free, len(self.weights), self.scale)

    def extend(self, assignment):
        if not 0 <= assignment < (1 << self.free):
            raise ValueError("invalid assignment")
        for row in self.rows:
            bit = sum(assignment >> j & 1 for j in row[:-1]) & 1
            assignment |= bit << row[-1]
        return assignment


class Planar:
    """A planar logical instance with all variable degrees at most three.

    Order the individual incidences first by variable and finally by check.
    Adjacent interchanges are triangles ABC, ACD and CDE. Their ports are
    A, B on the left and D, E on the right, with D=B and E=A. All inserted
    bits have weight one and are determined by the old assignment.
    """

    def __init__(self, base):
        self.base = base
        self.scale, self.free = base.scale, base.free
        self.weights = list(base.weights)
        self.rows = []
        self.swaps = 0
        # The reverse sets give a rotation system for the planarity check.
        self.reverse_bits, self.reverse_rows = set(), set()

        def wire(x):
            j = len(self.weights)
            self.weights.append(F(1))
            self.rows.append([x, j])
            return j

        ends = list(range(len(self.weights)))
        order, wires = [], []
        incidences = [j for row in base.rows for j in row]
        # Keep each variable's copies adjacent. Sorting the groups by
        # median destination shortens the network without changing its map.
        positions = [[] for _ in self.weights]
        for i, j in enumerate(incidences):
            positions[j].append(i)

        def destination(pair):
            group = positions[pair[1]]
            return group[len(group) // 2]

        for position, j in sorted(enumerate(incidences), key=destination):
            ends[j] = wire(ends[j])
            self.reverse_bits.add(ends[j])
            order.append(position)
            wires.append(ends[j])

        for target in range(len(order)):
            index = order.index(target, target)
            while index > target:
                i = index - 1
                a, b = wire(wires[i]), wire(wires[index])
                c = len(self.weights)
                d, e = c + 1, c + 2
                self.weights.extend([F(1)] * 3)
                self.reverse_bits.update((a, d))
                self.reverse_rows.update((len(self.rows), len(self.rows) + 1))
                self.rows.extend(([a, b, c], [a, c, d], [c, d, e]))
                order[i], order[index] = order[index], order[i]
                wires[i], wires[index] = d, e
                self.swaps += 1
                index = i
        self.auxiliary_count = len(self.rows)
        start = 0
        for row in base.rows:
            self.reverse_rows.add(len(self.rows))
            self.rows.append(wires[start : start + len(row)])
            start += len(row)
        self.precision = precision_bits(self.free, len(self.weights), self.scale)

    def extend(self, assignment):
        assignment = self.base.extend(assignment)
        for row in self.rows[: self.auxiliary_count]:
            bit = sum(assignment >> j & 1 for j in row[:-1]) & 1
            assignment |= bit << row[-1]
        return assignment


class Plan:
    def __init__(self, logical, amp, spacing=1):
        if spacing < 1:
            raise ValueError("the spacing must be positive")
        self.spacing = spacing
        self.logical, self.amp = logical, amp
        degree = Counter(j for row in logical.rows for j in row)
        self.types = {}
        self.chains = []
        for j, weight in enumerate(logical.weights):
            key = weight, degree[j]
            if key not in self.types:
                needed = 1 + (degree[j] - 1) * spacing if degree[j] else 0
                self.types[key] = synthesize(amp, weight, logical.precision, needed)
            self.chains.append(self.types[key])
        self.columns = sum(c.size for c in self.chains)
        self.checks = len(logical.rows) + sum(c.checks for c in self.chains)

    def summary(self):
        return {
            "t": str(self.amp.t),
            "row_width_at_most": self.amp.p + 1,
            "column_weight_at_most": 3,
            "attachment": "amplify" if self.amp.t < 1 else "attenuate",
            "attachment_bits": self.amp.size,
            "planar_routing": isinstance(self.logical, Planar),
            "spacing": self.spacing,
            "logical_bits": len(self.chains),
            "types": len(self.types),
            "precision_bits": self.logical.precision,
            "expanded_bits": self.columns,
            "expanded_checks": self.checks,
            "normalized_absolute_error_at_most": "1/64",
        }

    def rows(self):
        """Iterate all physical checks, storing one copy per tree type."""
        templates = {}
        ports = []
        offset = 0
        count = 0
        for chain in self.chains:
            if chain not in templates:
                block = Matrix()
                chain.emit(block)
                if (block.columns, len(block.rows)) != (chain.size, chain.checks):
                    raise ArithmeticError("incorrect tree size")
                templates[chain] = block.rows
            ports.append(offset)
            for row in templates[chain]:
                yield [offset + j for j in row]
            count += chain.checks
            offset += chain.size
        for row in self.logical.rows:
            yield [ports[j] for j in row]
            for j in row:
                ports[j] += self.spacing
            count += 1
        if offset != self.columns or count != self.checks:
            raise ArithmeticError("incorrect expansion size")

    def expand(self):
        matrix = Matrix()
        matrix.columns = self.columns
        matrix.rows = list(self.rows())
        return matrix

    def write(self, output):
        """Write the same instance as expand(), without storing the matrix."""
        output.write('{"rows":[')
        for i, row in enumerate(self.rows()):
            if i:
                output.write(",")
            output.write("[" + ",".join(map(str, row)) + "]")
        output.write('],"activities":[')
        activity = json.dumps([0, str(self.amp.t)], separators=(",", ":"))
        for start in range(0, self.columns, 4096):
            if start:
                output.write(",")
            output.write(",".join([activity] * min(4096, self.columns - start)))
        output.write("]}\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cnf", help="CNF in JSON format or - for stdin")
    parser.add_argument(
        "--threshold", type=int, required=True, help="H in 2*(#SAT-H)-1"
    )
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument(
        "--planar", action="store_true", help="replace crossings by planar XOR checks"
    )
    parser.add_argument(
        "--spacing", type=int, default=1, help="steps between consecutive ports"
    )
    parser.add_argument("--t", default="5/7", help="rational t > R_width, t != 1")
    parser.add_argument(
        "--emit", type=Path, help="write the full binary instance, which can be large"
    )
    args = parser.parse_args()
    try:
        text = sys.stdin.read() if args.cnf == "-" else Path(args.cnf).read_text()
        circuit = gap_circuit(json.loads(text), args.threshold)
        logical = Logical(circuit)
        if args.planar:
            logical = Planar(logical)
        plan = Plan(logical, amplify(F(args.t), args.width), args.spacing)
        summary = plan.summary()
        print(json.dumps(summary, indent=2), flush=True)
        if args.emit:
            with args.emit.open("x") as output:
                plan.write(output)
    except (ValueError, ArithmeticError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())
