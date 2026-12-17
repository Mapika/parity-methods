"""Exponents and binary success curves for local correction."""

from fractions import Fraction as F
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "src")]
from print_style import BLUE, RED, GUIDE, canvas, panel, export  # noqa: E402
from src.uniform.bounds import exponent, success_interval  # noqa: E402


def plot():
    figure = canvas(62)
    a = panel(figure, "a", 16, 5, 67, 43, 1)
    b = panel(figure, "b", 108, 5, 68, 43, 91)
    counts = list(range(3, 10))
    a.set(
        xlim=(2.7, 9.3),
        xticks=counts,
        ylim=(-0.02, 0.83),
        yticks=[x / 10 for x in range(0, 9, 2)],
        xlabel=r"Number of queries $r$",
        ylabel="Exponent of block length",
    )
    a.plot(
        counts,
        [1 - 2 / r for r in counts],
        color=RED,
        lw=1,
        marker="s",
        ms=2.9,
        label="Local decoding benchmark",
    )
    a.plot(
        counts,
        [float(exponent(r)) for r in counts],
        color=BLUE,
        lw=1,
        marker="o",
        ms=3,
        label="Smooth local correction",
    )
    a.legend(loc="lower right", borderaxespad=0.55)
    b.set(
        xlim=(0, 12.1),
        xticks=range(0, 13, 2),
        ylim=(0.53, 0.78),
        yticks=[0.55, 0.60, 0.65, 0.70, 0.75],
        xlabel="Corrupted positions (%)",
        ylabel="Sufficient success probability",
    )
    b.axhline(2 / 3, **GUIDE, label="Two-thirds success")
    grid = [F(i, 1000) for i in range(121)]
    for r, color in [(3, BLUE), (5, RED)]:
        for parity, style in [(False, "-"), (True, (0, (4, 2)))]:
            prob = [
                float(success_interval(r, x, product=parity, places=7)[1]) for x in grid
            ]
            b.plot(
                [float(100 * x) for x in grid],
                prob,
                color=color,
                lw=1,
                ls=style,
                label=rf"$r={r}$, " + ("parity" if parity else "adaptive"),
            )
    handles, labels = b.get_legend_handles_labels()
    b.legend(
        [handles[i] for i in (1, 2, 3, 4)],
        [labels[i] for i in (1, 2, 3, 4)],
        loc="upper right",
        borderaxespad=0.22,
        ncol=2,
    )
    export(
        figure,
        "query-counts",
        "Information exponents and sufficient success for local correction",
    )


if __name__ == "__main__":
    plot()
