"""Finite two-probe trees and realized matchings.

The four stored versions of a tree depend on its table alone. The masks
needed to witness a particular matching are chosen later, using the word.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

from .walk import Edge

Word = tuple[int, ...]
Palettes = tuple[tuple[int, ...], ...]


@dataclass(frozen=True)
class Tree:
    root: int
    second: tuple[int, ...]
    outputs: tuple[tuple[int, ...], ...]

    def __post_init__(self):
        q = len(self.second)
        if (
            q < 2
            or len(self.outputs) != q
            or any(len(row) != q for row in self.outputs)
        ):
            raise ValueError("use a common response alphabet and a square output table")
        if min(self.root, *self.second) < 0:
            raise ValueError("negative address")

    @property
    def q(self):
        return len(self.second)

    def follow(self, x: Word) -> Edge:
        a = x[self.root]
        v = self.second[a]
        return Edge(self.root, a, v, x[v], self.outputs[a][x[v]])

    def edges(self, palettes: Palettes):
        for a in palettes[self.root]:
            v = self.second[a]
            if v == self.root:
                raise ValueError("normalize repeated reads before taking edges")
            for b in palettes[v]:
                yield Edge(self.root, a, v, b, self.outputs[a][b])

    def masked(self, mask: int, spare: int) -> Tree:
        """High bit defaults read one. Low bit defaults read two.

        'spare' and 'spare+1' are private dummy addresses. The reply used for
        each overwritten read is zero, independently of any dummy reply.
        """
        if mask not in range(4) or spare <= max(self.root, *self.second):
            raise ValueError("bad mask or dummy address")
        children, outputs = [], []
        for raw in range(self.q):
            a = 0 if mask & 2 else raw
            same = not (mask & 2) and self.second[a] == self.root
            children.append(spare + 1 if (mask & 1 or same) else self.second[a])
            outputs.append(
                tuple(
                    self.outputs[a][0 if mask & 1 else a if same else b]
                    for b in range(self.q)
                )
            )
        return Tree(spare if mask & 2 else self.root, tuple(children), tuple(outputs))

    def pattern(self, x: Word, used: set[int]) -> int:
        root_used = self.root in used
        v = self.second[0 if root_used else x[self.root]]
        return 2 * root_used + (v in used)


def all_versions(trees: tuple[Tree, ...], n: int) -> tuple[Tree, ...]:
    if any(max(tree.root, *tree.second) >= n for tree in trees):
        raise ValueError("input tree refers to a nonexistent address")
    return tuple(
        tree.masked(mask, n + 8 * j + 2 * mask)
        for j, tree in enumerate(trees)
        for mask in range(4)
    )


def online(trees: tuple[Tree, ...], x: Word, target: int) -> tuple[Edge, ...]:
    """The greedy witness before palette deletions, using the original tree."""
    versions = all_versions(trees, len(x))
    padded = x + (0,) * (8 * len(trees))
    used = set()
    matched = []
    for j, tree in enumerate(trees):
        received = tuple(0 if i in used else u for i, u in enumerate(x))
        original = tree.follow(received)
        mask = tree.pattern(x, used)
        edge = versions[4 * j + mask].follow(padded)
        if edge.label != original.label or edge.v == edge.w or {edge.v, edge.w} & used:
            raise ArithmeticError("failed simulation")
        if original.label == target:
            matched.append(edge)
            used.update((edge.v, edge.w))
    return tuple(matched)


def maximum(pairs: tuple[tuple[int, int], ...]) -> tuple[tuple[int, int], ...]:
    """Exact exponential search on small realized graphs, with parallel edges merged."""
    if any(i == j for i, j in pairs):
        raise ValueError("matching graph has a loop")
    edges = tuple(sorted(set((min(i, j), max(i, j)) for i, j in pairs)))

    @lru_cache(maxsize=None)
    def solve(graph):
        if not graph:
            return ()
        v = graph[0][0]
        rest = tuple(edge for edge in graph if v not in edge)
        best = solve(rest)
        for i, j in graph:
            if i != v:
                continue
            trial = ((i, j),) + solve(tuple(edge for edge in rest if j not in edge))
            if len(trial) > len(best):
                best = trial
        return best

    return solve(edges)


def realized(versions: tuple[Tree, ...], x: Word, target: int, palettes: Palettes):
    if len(versions) % 4 or len(palettes) != len(x):
        raise ValueError("use all four versions and one palette per real address")
    word = x + (0,) * (2 * len(versions))
    full = palettes + ((0,),) * (2 * len(versions))
    pairs = tuple(
        (e.v, e.w)
        for tree in versions
        for e in tree.edges(full)
        if e.a == word[e.v] and e.b == word[e.w] and e.label == target
    )
    return maximum(pairs)[: len(versions) // 4]
