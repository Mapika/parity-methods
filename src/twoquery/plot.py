"""Show two merging paths and enumerate the ambiguity of incomplete records."""

from pathlib import Path
import sys
from math import log2

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "src")]
from print_style import BLUE, RED, GREEN, INK, canvas, panel, export  # noqa: E402
from src.twoquery.walk import square, multiplicity  # noqa: E402


def plot():
    figure = canvas(61)
    a = panel(figure, "a", 16, 5, 65, 42, 1)
    b = panel(figure, "b", 108, 5, 68, 42, 91)
    case = square(3)
    a.set(
        xlim=(-0.16, 3.16),
        ylim=(-0.25, 3.45),
        xticks=range(4),
        yticks=range(4),
        xlabel="Observation number",
        ylabel="Address",
    )
    for bits, color, marker in [((1, 0, 1), BLUE, "o"), ((1, 1, 0), RED, "s")]:
        path, _ = case.trace(0, bits)
        a.plot(
            [1, 2, 3],
            path[1:],
            marker=marker,
            markevery=[1],
            ms=3.4,
            lw=1.1,
            color=color,
        )
    a.plot([0, 1], (0, 1), marker="o", ms=3.3, color=INK, lw=1.1)
    a.plot([3], [3], "o", ms=3.3, color=INK)
    a.text(2, 0.79, "101", ha="center", va="top")
    a.text(2, 3.19, "110", ha="center", va="bottom")
    a.text(0.06, 2.98, "Move bits", ha="left", va="center", fontsize=6)
    a.text(0.06, 2.63, "1   Cross", ha="left", va="center", fontsize=6)
    a.text(0.06, 2.32, "0   Stay", ha="left", va="center", fontsize=6)

    sizes = range(1, 11)
    data = [multiplicity(t) for t in sizes]
    ticks = range(0, 9)
    b.set(
        xlim=(0.6, 10.4),
        ylim=(-0.45, 8.55),
        xticks=sizes,
        yticks=ticks,
        yticklabels=[str(2**p) for p in ticks],
        xlabel="Number of observations",
        ylabel="Most strings sharing a record",
    )
    for key, color, marker, name in [
        ("endpoint", GREEN, "^", "Endpoint alone"),
        ("with_first", RED, "s", "Endpoint and first move"),
        ("with_marks", BLUE, "o", "With marked bits"),
    ]:
        b.plot(
            sizes,
            [log2(row[key]) for row in data],
            marker=marker,
            color=color,
            lw=1,
            ms=3.4 if key == "with_first" else 3.1,
            mfc=color if key == "with_first" else "white",
            mew=0.75,
            label=name,
        )
    b.legend(loc="upper left", borderaxespad=0.22)
    export(
        figure, "two-query-walk", "Recovering a walk from its endpoint and marked steps"
    )


if __name__ == "__main__":
    plot()
