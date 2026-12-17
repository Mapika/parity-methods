"""Encode and recover a matching walk using exact rational probabilities.

Addresses and symbols in input files start at zero. Observation numbers
and record fields follow the paper, starting at one. A first move of zero
denotes an all-stay segment. Parallel labeled edges remain distinct.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from typing import NamedTuple

Vertex = tuple[int, int]


class Edge(NamedTuple):
    v: int
    a: int
    w: int
    b: int
    label: int

    @property
    def vertices(self) -> tuple[Vertex, Vertex]:
        return (self.v, self.a), (self.w, self.b)


@dataclass(frozen=True)
class Step:
    label: int
    edges: tuple[Edge, ...]
    matching: tuple[tuple[int, int], ...]

    def adjacency(self) -> dict[Vertex, list[Vertex]]:
        graph = defaultdict(list)
        for edge in self.edges:
            if edge.label == self.label:
                a, b = edge.vertices
                graph[a].append(b)
                graph[b].append(a)
        return graph

    def partners(self) -> dict[int, int]:
        return {a: b for u, v in self.matching for a, b in ((u, v), (v, u))}


@dataclass(frozen=True)
class Record:
    stop: int
    first: int
    end: int
    # The formal code pads these bits to the supplied mark allowance.
    choices: tuple[int, ...]


@dataclass(frozen=True)
class Test:
    # Times in this mapping run from the first move to the end of the segment.
    pools: dict[int, frozenset[Vertex]]
    marks: tuple[int, ...]


@dataclass(frozen=True)
class Experiment:
    answers: tuple[int, ...]
    steps: tuple[Step, ...]
    limit: int  # 2^(S/4), strict threshold on the reciprocal path probability
    weight: int = 1  # reference weight R of a stay

    def vertex(self, address: int) -> Vertex:
        if not 0 <= address < len(self.answers):
            raise ValueError("invalid address")
        return address, self.answers[address]

    def __post_init__(self):
        if not self.answers or self.limit < 2 or self.weight < 1:
            raise ValueError("require answers, limit >= 2 and weight >= 1")
        for step in self.steps:
            for edge in step.edges:
                self.vertex(edge.v)
                self.vertex(edge.w)
                if edge.v == edge.w:
                    raise ValueError("self edge")
            graph = step.adjacency()
            seen = set()
            for u, v in step.matching:
                if u in seen or v in seen:
                    raise ValueError("not a matching")
                if self.vertex(v) not in graph[self.vertex(u)]:
                    raise ValueError("matched edge absent at actual answers and label")
                seen.update((u, v))

    def test(self, first: int, stop: int, start: Vertex) -> Test:
        """Determine marks from the graphs, labels and start symbol alone.

        best tracks the greatest probability of any *one* hypothetical
        prefix per endpoint. Summing probabilities would change the test.
        """
        if not 1 <= first <= stop <= len(self.steps):
            raise ValueError("bad segment indices")
        best = {start: Fraction(1)}
        pools = {}
        marks = []
        for t in range(first, stop + 1):
            step = self.steps[t - 1]
            pools[t] = frozenset(best)
            graph = step.adjacency()
            if any(w in best for v in best for w in graph[v]):
                marks.append(t)
            following = {}
            for v, prob in best.items():
                unit = prob / (self.weight + len(graph[v]))
                for w in (v, *graph[v]):
                    p = unit * self.weight if v == w else unit
                    if p * self.limit > 1 and p > following.get(w, 0):
                        following[w] = p
            best = following
        return Test(pools, tuple(marks))

    def trace(
        self, start: int, bits: tuple[int, ...]
    ) -> tuple[tuple[int, ...], tuple[Fraction, ...]]:
        """Actual positions, then the reference factors for the chosen walk."""
        self.vertex(start)
        if len(bits) != len(self.steps):
            raise ValueError("one bit per observation required")
        route = [start]
        probs = []
        for bit, step in zip(bits, self.steps):
            v = route[-1]
            graph, mates = step.adjacency(), step.partners()
            if bit not in (0, 1) or (bit and v not in mates):
                raise ValueError("illegal bit at actual vertex")
            probs.append(
                Fraction(
                    1 if bit else self.weight, self.weight + len(graph[self.vertex(v)])
                )
            )
            route.append(mates[v] if bit else v)
        return tuple(route), tuple(probs)

    def encode(self, start: int, bits: tuple[int, ...]) -> tuple[Record, ...]:
        """Cut at the first cost crossing. Overshoots are allowed."""
        route, probs = self.trace(start, bits)
        records = []
        first, prob = 0, Fraction(1)
        for t, factor in enumerate(probs, start=1):
            if bits[t - 1] and not first:
                first = t
            prob *= factor
            if t == len(bits) or prob * self.limit <= 1:
                marks = (
                    self.test(first, t, self.vertex(route[first - 1])).marks
                    if first
                    else ()
                )
                records.append(
                    Record(t, first, route[t], tuple(bits[i - 1] for i in marks))
                )
                first, prob = 0, Fraction(1)
        return tuple(records)

    def decode(self, start: int, records: tuple[Record, ...]) -> tuple[int, ...]:
        """Recover one segment backwards, without enumerating strings."""
        self.vertex(start)
        bits = [0] * len(self.steps)
        previous, initial = 0, start
        for record in records:
            stop, first, end, choices = (
                record.stop,
                record.first,
                record.end,
                record.choices,
            )
            self.vertex(end)
            if not previous < stop <= len(bits):
                raise ValueError("bad stop")
            if first:
                if not previous < first <= stop:
                    raise ValueError("bad first move")
                test = self.test(first, stop, self.vertex(initial))
                if len(choices) != len(test.marks):
                    raise ValueError("wrong number of mark bits")
                known = dict(zip(test.marks, choices))
                v = end
                for t in range(stop, first - 1, -1):
                    mate = self.steps[t - 1].partners().get(v)
                    pool = test.pools[t]
                    candidates = [
                        (bit, w)
                        for bit, w in ((0, v), (1, mate))
                        if w is not None
                        and self.vertex(w) in pool
                        and (t not in known or bit == known[t])
                    ]
                    if len(candidates) != 1:
                        raise ValueError("inconsistent predecessor")
                    bits[t - 1], v = candidates[0]
                if v != initial or bits[first - 1] != 1:
                    raise ValueError("wrong segment start")
            previous, initial = stop, end
        answer = tuple(bits)
        if self.encode(start, answer) != records:
            raise ValueError("noncanonical or incomplete records")
        return answer


def square(count: int) -> Experiment:
    """Full matchings on a square, with directions 1, 2, 2, 1 repeated."""
    if count < 0:
        raise ValueError("negative count")
    steps = []
    for t in range(count):
        mask = (1, 2, 2, 1)[t % 4]
        pairs = tuple((v, v ^ mask) for v in range(4) if not v & mask)
        edges = tuple(Edge(v, 0, w, 0, mask) for v, w in pairs)
        steps.append(Step(mask, edges, pairs))
    return Experiment((0,) * 4, tuple(steps), 2 ** (count + 1))


def multiplicity(count: int) -> dict[str, int]:
    """Largest number of strings sharing each kind of record on the square."""
    case = square(count)
    end, partial, complete = Counter(), Counter(), Counter()
    for bits in product(range(2), repeat=count):
        code = case.encode(0, bits)
        if bits != case.decode(0, code):
            raise ArithmeticError("round trip failed")
        end[case.trace(0, bits)[0][-1]] += 1
        partial[tuple((r.stop, r.first, r.end) for r in code)] += 1
        complete[code] += 1
    return dict(
        observations=count,
        endpoint=max(end.values()),
        with_first=max(partial.values()),
        with_marks=max(complete.values()),
    )


def read_case(path: Path) -> tuple[Experiment, int, tuple[int, ...]]:
    raw = json.loads(path.read_text())
    steps = tuple(
        Step(
            item["label"],
            tuple(Edge(*e) for e in item["edges"]),
            tuple(tuple(pair) for pair in item["matching"]),
        )
        for item in raw["steps"]
    )
    case = Experiment(tuple(raw["answers"]), steps, raw["limit"], raw.get("weight", 1))
    return case, raw["start"], tuple(raw["bits"])


def report(case: Experiment, start: int, bits: tuple[int, ...]) -> dict:
    route, probs = case.trace(start, bits)
    code = case.encode(start, bits)
    marks = [
        case.test(r.first, r.stop, case.vertex(route[r.first - 1])).marks
        if r.first
        else ()
        for r in code
    ]
    return {
        "route": route,
        "reference_factors": [str(p) for p in probs],
        "marks": marks,
        "records": [asdict(r) for r in code],
        "recovered": case.decode(start, code),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", type=Path)
    print(json.dumps(report(*read_case(parser.parse_args().case)), indent=2))
