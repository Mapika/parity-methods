"""Show the angle threshold, two finite scales and the wiring of the reductions."""

from decimal import Decimal
import json
from pathlib import Path
import sys

import numpy as np
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, LogFormatterMathtext, NullLocator

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from print_style import (  # noqa: E402
    BLUE,
    GREEN,
    GUIDE,
    INK,
    PURPLE,
    RED,
    canvas,
    export,
    panel,
)
from transition.forest import radius  # noqa: E402


def zero_gaps():
    """Two deterministic enclosures at each bit budget. Subtract in decimal."""
    rows = json.loads((ROOT / "benchmarks/transition/reference/trees.json").read_text())
    critical = Decimal(2).sqrt() - 1
    m, pair, star = [], [], []
    for row in rows:
        n = row["columns"]
        lo, hi = Decimal(row["lower"]), Decimal(row["upper"])
        assert critical < lo < hi and hi - lo <= Decimal("1e-18")
        a, b = radius(n, 3, 18)
        assert 0 < b - a <= 2 and Decimal(a).scaleb(-18) > critical
        m.append(n)
        pair.append(float((lo + hi) / 2 - critical))
        star.append(float(Decimal(a + b).scaleb(-18) / 2 - critical))
    return np.array(m, dtype=float), np.array(pair), np.array(star)


def phase():
    """Increasing check width shrinks the easy interval. Column bounds change the gap exponent."""
    fig = canvas(61)
    ax = panel(fig, "a", 12, 6, 70, 38, 1)
    widths = (12, 8, 6, 5, 4, 3)
    y = np.arange(len(widths))
    b = 1 / (np.array(widths) - 1)
    ax.hlines(y, 0, b, color=BLUE, lw=4.2)
    ax.hlines(y, b, 2, color=RED, lw=1.8)
    ax.scatter(b, y, color=GREEN, edgecolor=INK, s=26, lw=0.5, zorder=4)
    for x in (0, 1, 2):
        ax.plot(
            np.full(y.size, x),
            y,
            "|",
            color=INK,
            ms=7,
            mew=1.6,
            clip_on=False,
            zorder=4,
        )
    ax.set(
        xlim=(0, 2),
        ylim=(-0.55, len(widths) - 0.45),
        yticks=range(len(widths)),
        yticklabels=widths,
        xticks=[0, 0.5, 1, 1.5, 2],
        xticklabels=["0", r"$\pi/8$", r"$\pi/4$", r"$3\pi/8$", r"$\pi/2$"],
        xlabel=r"Common angle $\theta$",
        ylabel=r"Check width $r$",
    )
    ax.tick_params(axis="y", length=0, pad=4)
    ax.spines["left"].set_visible(False)
    handles = [
        Line2D([], [], color=BLUE, lw=4.2),
        Line2D([], [], marker="o", ls="", color=GREEN, mec=INK, ms=5.1),
        Line2D([], [], color=RED, lw=1.8),
        Line2D([], [], color=INK, ls="", marker="|", ms=7, mew=1.6),
    ]
    ax.legend(
        handles,
        ["FPTAS", "FPRAS", "#P-hard", "Exact"],
        loc="upper center",
        bbox_to_anchor=(0.5, -0.288),
        ncol=4,
        handlelength=1.6,
    )
    ax = panel(fig, "b", 106, 6, 71, 38, 90)
    m, pair, star = zero_gaps()
    ax.set(
        xscale="log",
        yscale="log",
        xlim=(5, 2.7e10),
        ylim=(1e-11, 0.34),
        xlabel=r"Bit budget $m$",
        ylabel=r"Excess over $R_3$",
    )
    for axis, exp in [(ax.xaxis, [1, 4, 7, 10]), (ax.yaxis, [-10, -8, -6, -4, -2])]:
        axis.set_major_locator(FixedLocator(np.power(10.0, exp)))
        axis.set_minor_locator(NullLocator())
        axis.set_major_formatter(LogFormatterMathtext())
    ax.plot(m, pair, "o", color=BLUE, label="Tree pair, $c=3$", zorder=4)
    ax.plot(m, star, "^", color=RED, label="Forest radius, any $c$", ms=3.8, zorder=4)
    r = np.sqrt(2) - 1
    leading = (1 + r * r) * np.log(1 / r) / 2
    ax.plot(m, pair[-1] * (m / m[-1]) ** -0.75, **GUIDE)
    ax.plot(m, leading / m, **GUIDE)
    ax.text(8e7, 3e-6, r"$m^{-3/4}$", ha="center")
    ax.text(5e5, 6e-8, r"$m^{-1}$", ha="center")
    ax.legend(loc="upper center", bbox_to_anchor=(0.5, -0.288), ncol=2)
    export(
        fig, "transition", "Imaginary evaluations and finite zero gaps at width three"
    )


def schematic(fig, name, left, margin):
    ax = panel(fig, name, left, 3, 82, fig.get_figheight() * 25.4 - 5, margin)
    ax.set(xlim=(0, 210), ylim=(125, 0), xticks=[], yticks=[])
    ax.set_axis_off()
    return ax


def edge(ax, p, q, color=INK, lw=0.8):
    ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=lw, zorder=1)


def node(ax, p, color=BLUE, kind="o"):
    ax.plot(
        *p, kind, color=color, ms=5 if kind == "o" else 4.2, mew=0.35, mec=INK, zorder=3
    )


def check(ax, p, *points):
    for v in points:
        edge(ax, p, v)
    node(ax, p, INK, "s")


def label(ax, p, name):
    ax.text(*p, name, va="center", ha="center")


def diagrams():
    """A fourteen-bit tree amplifies a ratio. Three local XOR checks exchange two bits."""
    fig = canvas(64.23)
    ax = schematic(fig, "a", 5, 1)
    root, a = (24, 58), (76, 58)
    node(ax, root)
    node(ax, a, GREEN)
    for start in ((5, 58), (24, 79)):
        edge(ax, root, start, BLUE, 1.2)
    check(ax, (49, 58), root, a)
    check(ax, (104, 22), a, (138, 12), (138, 32))
    for j in (12, 32):
        node(ax, (138, j), GREEN)
    check(ax, (104, 88), a, (138, 61), (138, 105))
    for y in (61, 105):
        node(ax, (138, y), RED)
        for z in (y - 11, y + 11):
            check(ax, (170, z), (138, y), (201, z - 5), (201, z + 5))
            node(ax, (201, z - 5), GREEN)
            node(ax, (201, z + 5), GREEN)
    label(ax, (24, 46), r"$-48/17$")
    label(ax, (70, 46), r"$96\mathrm{i}/17$")
    label(ax, (128, 51), r"$-8\mathrm{i}/9$")
    label(ax, (122, 118), r"$-8\mathrm{i}/9$")
    label(ax, (155, 22), r"$\mathrm{i}/2$")
    label(ax, (24, 88), "Backbone")
    handles = [
        Line2D([], [], marker=mark, ls="", color=color, mec=INK, ms=size)
        for mark, color, size in (("o", "none", 5), ("s", INK, 4.2))
    ]
    ax.legend(handles, ["Bit", "Parity check"], loc="lower left", ncol=2)
    ax = schematic(fig, "b", 95, 91)
    a, b, c, d, e = (42, 23), (42, 101), (105, 101), (168, 23), (168, 101)
    for x, y in (a, b, d, e):
        edge(ax, (x, y), (x + (-25 if x == 42 else 25), y))
    check(ax, (63, 74), a, b, c)
    check(ax, (105, 48), a, c, d)
    check(ax, (147, 74), c, d, e)
    for p in (a, e):
        node(ax, p)
    for p in (b, d):
        node(ax, p, RED)
    node(ax, c, PURPLE)
    for x, y, name in (
        (17, 23, "a"),
        (17, 101, "b"),
        (193, 23, "d=b"),
        (193, 101, "e=a"),
    ):
        label(ax, (x, y - 10), f"${name}$")
    label(ax, (105, 114), r"$c=a+b$")
    export(
        fig,
        "parity-routes",
        "Tree amplification and the planar interchange of two bits",
    )


def selector():
    """The selector copies a bit to two pairs. A meeting of pairs has four swaps."""
    fig = canvas(54.62)
    ax = schematic(fig, "a", 5, 1)
    for y in (25, 88):
        ax.plot([4, 4, 49, 4], [y - 19, y + 19, y, y - 19], color=INK, lw=0.7)
        label(ax, (17, y), "Tree")
        node(ax, (49, y))
        edge(ax, (49, y), (73, 56))
    check(ax, (73, 56), (97, 32))
    check(ax, (97, 66), (97, 32), (97, 100))
    for x, y, name, color in ((97, 32, "a", BLUE), (97, 100, "b", RED)):
        edge(ax, (x, y), (131, y))
        node(ax, (x, y), PURPLE)
        label(ax, (x if y == 32 else x - 9, y - 12), r"$s$")
        check(ax, (131, y))
        for i in (0, 1):
            yy = y + 13 * (2 * i - 1)
            edge(ax, (131, y), (157, yy))
            edge(ax, (157, yy), (204, yy), color, 1.2)
            node(ax, (157, yy), color)
            label(ax, (181, yy - 8), "$" + name + ("+s" if i else "") + "$")
    ax = schematic(fig, "b", 95, 91)
    tracks = [27, 54, 81, 108]
    names = [r"$a$", r"$\bar a$", r"$b$", r"$\bar b$"]
    colors = [BLUE, BLUE, RED, RED]
    order = list(range(4))
    x0 = 19
    for i, y in enumerate(tracks):
        label(ax, (9, y), names[i])
    for step, j in enumerate((1, 0, 2, 1)):
        x = x0 + 43 * step
        for i in range(4):
            k = i + 1 if i == j else i - 1 if i == j + 1 else i
            edge(ax, (x, tracks[i]), (x + 43, tracks[k]), colors[order[i]], 1.2)
        y = (tracks[j] + tracks[j + 1]) / 2
        node(ax, (x + 21.5, y), PURPLE, "D")
        label(ax, (x + 21.5, y - 11), r"$\bar p$" if step in (0, 3) else r"$p$")
        order[j], order[j + 1] = order[j + 1], order[j]
    for i, j in enumerate(order):
        label(ax, (202, tracks[i]), names[j])
    export(fig, "paired-wires", "Selector slice and the four ordinary wire swaps")


if __name__ == "__main__":
    phase()
    diagrams()
    selector()
