"""Plot the scalar endpoint and certified binary linear dimension bounds."""

from math import log10
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))
from print_style import BLUE, RED, GREEN, GUIDE, canvas, panel, export  # noqa: E402
from src.odd.bounds import Parameters, threshold, search, urn  # noqa: E402


def plot():
    fig = canvas(61)
    left = panel(fig, "a", 16, 5, 67, 42, 1)
    right = panel(fig, "b", 108, 5, 68, 42, 91)
    xs = range(3, 22, 2)
    left.set(
        xlim=(2.6, 21.5),
        xticks=xs,
        ylim=(0.51, 0.86),
        yticks=[0.55, 0.60, 0.65, 0.70, 0.75, 0.80, 0.85],
        xlabel=r"Number of queries $r$",
        ylabel="Success probability",
    )
    left.axhline(2 / 3, **GUIDE, label="Two-thirds success")
    left.plot(
        xs,
        [1 - float(threshold(r)[0]) for r in xs],
        color=BLUE,
        marker="o",
        ms=3.0,
        lw=1,
        label="Sufficient for the bound",
    )
    left.plot(
        xs,
        [1 - float(urn(10**6, r, 450000)) for r in xs],
        color=RED,
        marker="s",
        ms=2.9,
        lw=1,
        label="Maximum at 45% corruption",
    )
    left.legend(loc="upper right", borderaxespad=0.35)
    right.set(
        xlim=(4.8, 11.2),
        ylim=(-7.4, 0.3),
        xticks=range(5, 12),
        xticklabels=[rf"$10^{{{e}}}$" for e in range(5, 12)],
        yticks=range(-7, 1),
        yticklabels=[rf"$10^{{{e}}}$" if e else "1" for e in range(-7, 1)],
        xlabel=r"Block length $n$",
        ylabel="Upper bound on binary linear rate",
    )
    for r, color, marker in ((3, BLUE, "o"), (5, RED, "s"), (7, GREEN, "^")):
        exponents = list(range(5, 12))
        values = []
        for e in exponents:
            n = 10**e
            p = Parameters(n, 2, r, n // 10)
            values.append(log10(search(p)["upper"]["dimension"] / n))
        right.plot(
            exponents,
            values,
            marker=marker,
            lw=1,
            ms=3.0,
            color=color,
            label=rf"$r={r}$",
        )
    right.legend(loc="lower left", borderaxespad=0.35)
    export(
        fig, "odd-queries", "Nonlinear correction thresholds and certified linear rates"
    )


if __name__ == "__main__":
    plot()
