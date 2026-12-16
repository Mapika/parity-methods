"""Joint information and repair spectrum, and small collinear packings."""

from fractions import Fraction
from pathlib import Path
import sys

import numpy as np
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, LogFormatterMathtext, NullLocator

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))
from print_style import (  # noqa: E402
    BLUE,
    INK,
    RED,
    canvas,
    export,
    panel,
)
from src.repair.binary import Field  # noqa: E402
from src.repair.packets import packet  # noqa: E402


def gap(g):
    return Fraction(8, 15 * (2**g - 1))


def spectrum():
    """Each colored interval consists entirely of attainable limit pairs."""
    fig = canvas(58)
    ax = panel(fig, "a", 16, 5, 68, 40, 1)
    ax.set(
        xlim=(0.251, 0.339),
        ylim=(0, 0.275),
        xticks=[9 / 35, 0.28, 0.30, 49 / 155, 1 / 3],
        xticklabels=["9/35", "0.28", "0.30", "49/155", "1/3"],
        yticks=np.arange(6) / 20,
        xlabel=r"Limiting repair density $\nu/(m-1)$",
        ylabel=r"Limiting dimension $k/(\log_2 m)^2$",
    )
    for g in (2, 3, 5, 7, 9):
        x = float(Fraction(1, 3) - gap(g)) if g != 2 else 1 / 3
        y = 1 / (2 * g)
        color = RED if g == 2 else BLUE
        ax.vlines(x, 0, y, color=color, lw=1.4, zorder=3)
        ax.plot(x, y, marker="s" if g == 2 else "o", ms=3.4, color=color)
        if g in (2, 3, 5):
            ax.annotate(
                {2: r"$g=2$", 3: r"$g=3$", 5: r"$g=5$"}[g],
                (x, y),
                xytext=((-5, 0) if g == 2 else (0, 5)),
                textcoords="offset points",
                ha="right" if g == 2 else "center",
                va="center" if g == 2 else "bottom",
            )
    ax = panel(fig, "b", 106, 5, 71, 40, 90)
    gs = np.arange(3, 20, 2)
    a = np.array([float(gap(int(g))) for g in gs])
    ax.set(
        yscale="log",
        xlim=(2.3, 19.7),
        ylim=(5e-7, 0.35),
        xlabel=r"Odd field degree $g$",
        ylabel="Shortfall from fractional density",
        xticks=gs,
    )
    ax.yaxis.set_major_locator(FixedLocator(np.power(10.0, [-6, -5, -4, -3, -2, -1])))
    ax.yaxis.set_major_formatter(LogFormatterMathtext())
    ax.yaxis.set_minor_locator(NullLocator())
    ax.plot(gs, 2.5 * a, "s", color=RED, label="Up to three helpers", ms=3.4)
    ax.plot(gs, a, "o", color=BLUE, label="Up to five helpers", ms=3.4)
    ax.legend(loc="upper right", borderaxespad=0.25, handletextpad=0.2)
    export(
        fig,
        "repair-spectrum",
        "Limiting dimension and availability for binary codes with dual distance four",
    )


def incidence(ax, n):
    """Use the actual repair witnesses. Count helpers separately on each ray."""
    s = tuple(range(1, n))
    v = packet(Field(3), s)
    ax.set(
        xlim=(-0.55, n - 0.45),
        ylim=(len(v.extras) - 0.45, -0.55),
        xticks=range(n),
        xticklabels=["Z", *s],
        yticks=range(len(v.extras)),
        yticklabels=range(1, len(v.extras) + 1),
        xlabel="Ray in the five-ray group" if n == 5 else "Ray",
        ylabel="Omitted ray" if n == 5 else "Fano line",
    )
    ax.tick_params(length=0, pad=4)
    for i, row in enumerate(v.extras):
        cols = [j for j, _ in row]
        ax.hlines(i, 0, max(cols), color=INK, lw=0.45, zorder=1)
        for j in sorted(set(cols)):
            if cols.count(j) == 1:
                ax.plot(j, i, "o", color=BLUE, ms=4.4, zorder=3)
            else:
                ax.plot(j, i, "s", color=RED, ms=5.1, zorder=3)


def packet_plot():
    fig = canvas(63)
    ax = panel(fig, "a", 12, 5, 39, 39, 1)
    incidence(ax, 5)
    ax = panel(fig, "b", 69, 5, 47, 39, 56)
    incidence(ax, 8)
    ax = panel(fig, "c", 133, 5, 44, 39, 121)
    ax.set(
        xlim=(0.45, 8.52),
        ylim=(0, 8),
        xticks=[1, 2, 3, 4, 5, 6, 7, 8],
        yticks=[0, 2, 4, 6, 8],
        xlabel="Ray",
        ylabel="Helpers used",
    )
    ax.set_xticklabels(["Z", 1, 2, 3, 4, 5, 6, 7])
    items = packet(Field(3), tuple(range(1, 8))).extras
    total = np.zeros(8, int)
    split = np.zeros(8, int)
    for row in items:
        for j, _ in row:
            total[j] += 1
        split[row[0][0]] += 2
    ax.bar(range(1, 9), total - split, color=BLUE, width=0.68)
    ax.bar(range(1, 9), split, bottom=total - split, color=RED, width=0.68)
    symbols = [
        Line2D([], [], marker=m, ls="", ms=5, color=c)
        for m, c in (("o", BLUE), ("s", RED))
    ]
    fig.legend(
        symbols,
        ["Single helper", "Pair replacing one point"],
        ncol=2,
        loc="lower center",
        bbox_to_anchor=(0.5, -0.01),
    )
    export(
        fig,
        "repair-packets",
        "One- and two-helper contributions in the five- and eight-ray constructions",
    )


if __name__ == "__main__":
    spectrum()
    packet_plot()
