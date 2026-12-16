"""Recreate the transition and circuit figures with the shared print style."""

from decimal import Decimal
import json
from pathlib import Path
import sys

import numpy as np
from matplotlib.lines import Line2D

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "src"))
from figure_style import (  # noqa: E402
    BLACK,
    BLUE,
    GREY,
    PALE,
    PLUM,
    RUST,
    TEAL,
    axes,
    canvas,
    letter,
    logaxis,
    save,
    text,
)


def phase():
    fig = canvas(181)
    letter(fig, 0, 8, "a")
    text(fig, 17, 8, "Complexity by check width", 9.4, ha="left", weight="bold")
    ax = axes(fig, 33, 26, 184, 100)
    widths = (12, 6, 4, 3)
    for y, r in enumerate(widths):
        b = 1 / (r - 1)
        ax.barh(y, b, height=0.54, color=TEAL)
        ax.barh(y, 2 - b, left=b, height=0.54, color=RUST)
        ax.plot(b, y, "o", color=PLUM, mec="white", ms=6.9, mew=0.85, zorder=6)
        for x in (0, 1, 2):
            ax.vlines(
                x, y - 0.33, y + 0.33, color="white", lw=5, zorder=5, clip_on=False
            )
            ax.vlines(
                x, y - 0.33, y + 0.33, color=BLUE, lw=2.2, zorder=6, clip_on=False
            )
    ax.set(
        xlim=(0, 2),
        ylim=(-0.56, 3.55),
        yticks=range(4),
        yticklabels=widths,
        xticks=[0, 0.5, 1, 1.5, 2],
        xticklabels=["0", r"$\pi/8$", r"$\pi/4$", r"$3\pi/8$", r"$\pi/2$"],
    )
    ax.tick_params(axis="y", length=0, pad=4)
    ax.spines["left"].set_visible(False)
    ax.set_xlabel(r"Common angle $\theta$", labelpad=2)
    ax.set_ylabel(r"Width $r$", labelpad=4)
    handles = [
        Line2D([], [], color=TEAL, lw=4.2),
        Line2D([], [], marker="o", ls="", color=PLUM, ms=5.2),
        Line2D([], [], color=RUST, lw=4.2),
        Line2D([], [], color=BLUE, ls="", marker="|", ms=9, mew=2),
    ]
    fig.legend(
        handles,
        ["FPTAS", "FPRAS", "#P-hard", "Exact"],
        loc="lower center",
        bbox_to_anchor=(122 / 468, 2 / 181),
        ncol=4,
        handlelength=1.1,
        columnspacing=1.15,
        handletextpad=0.45,
        fontsize=7.6,
    )
    letter(fig, 239, 8, "b")
    text(fig, 256, 8, "First tree zero at width three", 9.4, ha="left", weight="bold")
    ax = axes(fig, 285, 26, 175, 100)
    samples = json.loads(
        (ROOT / "benchmarks/transition/reference/trees.json").read_text()
    )
    critical = Decimal(2).sqrt() - 1
    m = np.asarray([s["columns"] for s in samples], dtype=float)
    gap = np.asarray(
        [
            float((Decimal(s["lower"]) + Decimal(s["upper"])) / 2 - critical)
            for s in samples
        ]
    )
    logaxis(ax, "x", [1, 4, 7, 10], (5, 2.7e10))
    logaxis(ax, "y", [-8, -6, -4, -2, 0], (5e-9, 1.05))
    ax.set_xlabel(r"Number of bits $m$", labelpad=1.9)
    ax.set_ylabel(r"Gap $t_d - (\sqrt{2}-1)$", labelpad=2)
    ax.grid(which="major", axis="y", color=PALE, alpha=0.65, lw=0.44)
    ax.plot(m, gap, "o", mec="white", ms=4.5, mew=0.45, color=TEAL, zorder=3)
    guide = m ** (-0.75) * gap[-1] * m[-1] ** 0.75
    ax.plot(m, guide, color=BLACK, lw=0.85, ls=(0, (3, 1.6)), zorder=1)
    ax.legend(
        ["Certified brackets", r"Guide $\propto m^{-3/4}$"],
        loc="upper right",
        bbox_to_anchor=(1, 1.03),
        labelspacing=0.55,
        fontsize=7.6,
    )
    text(fig, 372, 169, r"Depths 1–16   ·   Bracket width $10^{-18}$", 7.65, color=GREY)
    save(
        fig, "transition", "Complexity of imaginary evaluations and the first tree zero"
    )


def diagrams():
    fig = canvas(167)
    letter(fig, 0, 8, "a")
    text(fig, 17, 8, r"Amplification at $t=1/2$", 9.4, ha="left", weight="bold")
    letter(fig, 240, 8, "b")
    text(fig, 257, 8, "A planar swap", 9.4, ha="left", weight="bold")
    ax = axes(fig, 0, 0, 468, 167)
    ax.set(xlim=(0, 468), ylim=(167, 0))
    ax.axis("off")

    def edge(p, q, color=GREY):
        ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=1, zorder=1)

    def bit(p, color=TEAL):
        ax.plot(*p, "o", color=color, ms=6.9, mew=0.7, mec="white", zorder=3)

    def check(p, *points):
        for v in points:
            edge(p, v)
        ax.plot(*p, "s", ms=5.8, color=BLACK, mew=0.4, mec="white", zorder=3)

    root, a = (22, 73), (74, 73)
    bit(root, BLUE)
    bit(a)
    for start in ((5, 73), (22, 93)):
        edge(root, start, BLUE)
    check((47, 73), root, a)
    check((104, 35), a, (138, 25), (138, 45))
    for j in (25, 45):
        bit((138, j))
    check((104, 107), a, (138, 80), (138, 134))
    for y in (80, 134):
        bit((138, y), RUST)
        for z in (y - 13, y + 13):
            check((170, z), (138, y), (202, z - 6), (202, z + 6))
            bit((202, z - 6))
            bit((202, z + 6))
    text(fig, 22, 57, r"$-48/17$", 8.3, color=BLUE)
    text(fig, 67, 55, r"$96\mathrm{i}/17$", 8.3, color=TEAL)
    text(fig, 131, 69, r"$-8\mathrm{i}/9$", 7.9, color=RUST)
    text(fig, 111, 135, r"$-8\mathrm{i}/9$", 7.9, color=RUST)
    text(fig, 159, 35, r"$\mathrm{i}/2$", 8.3, color=TEAL)
    text(fig, 3, 111, "Backbone", 7.9, ha="left", color=BLUE)
    bit((7, 148))
    text(fig, 16, 148, "Bit", 7.8, ha="left")
    check((40, 148))
    text(fig, 49, 148, "Parity check", 7.8, ha="left")

    a, b, c, d, e = (294, 36), (294, 119), (357, 119), (420, 36), (420, 119)
    for x, y in (a, b, d, e):
        edge((x, y), (x + (-23 if x == 294 else 23), y))
    check((315, 90), a, b, c)
    check((357, 61), a, c, d)
    check((399, 90), c, d, e)
    for p in (a, e):
        bit(p, BLUE)
    for p in (b, d):
        bit(p, RUST)
    bit(c, PLUM)
    for x, y, label, color in (
        (260, 36, "a", BLUE),
        (260, 119, "b", RUST),
        (451, 36, "d=b", RUST),
        (451, 119, "e=a", BLUE),
    ):
        text(fig, x, y - 10, f"${label}$", 8.9, color=color)
    text(fig, 357, 134, r"$c=a\oplus b$", 8.6, color=PLUM)
    text(fig, 357, 156, "Each input pair has one extension", 7.9, color=GREY)
    save(
        fig,
        "parity-routes",
        "Tree amplification and the planar interchange of two bits",
    )


def selector():
    fig = canvas(142)
    letter(fig, 0, 8, "a")
    text(fig, 17, 8, "The selector and two input pairs", 9.4, ha="left", weight="bold")
    letter(fig, 228, 8, "b")
    text(fig, 245, 8, "One meeting of two pairs", 9.4, ha="left", weight="bold")
    ax = axes(fig, 0, 0, 468, 142)
    ax.set(xlim=(0, 468), ylim=(142, 0))
    ax.axis("off")

    def edge(p, q, color=GREY):
        ax.plot([p[0], q[0]], [p[1], q[1]], color=color, lw=1, zorder=1)

    def node(x, y, kind="o", color=BLACK):
        ax.plot(
            x,
            y,
            kind,
            color=color,
            ms=6.6 if kind == "o" else 5.5,
            mew=0.6,
            mec="white",
            zorder=3,
        )

    for y in (35, 91):
        ax.fill([4, 4, 50], [y - 14, y + 14, y], fc="#dfebf7", ec=BLUE, lw=0.75)
        text(fig, 17, y, "Tree", 7.4, color=BLUE)
        node(50, y, color=BLUE)
        edge((50, y), (75, 63))
    node(75, 63, "s")
    edge((75, 63), (99, 41))
    edge((99, 41), (99, 102))
    node(99, 71, "s")
    for x, y, name, color in ((99, 41, "a", TEAL), (99, 102, "b", RUST)):
        edge((x, y), (133, y))
        node(x, y, color=PLUM)
        text(fig, 99 if y == 41 else 88, y - 12, r"$s$", 8.8, color=PLUM)
        node(133, y, "s")
        for i in (0, 1):
            yy = y + 11 * (2 * i - 1)
            edge((133, y), (163, yy))
            edge((163, yy), (206, yy), color)
            node(163, yy, color=color)
            label = name if not i else name + r"\oplus s"
            text(fig, 185, yy - 6, "$" + label + "$", 8.4, color=color)
    text(fig, 104, 132, r"Root check $r_1\oplus r_2=s$", 8.1, color=GREY)

    tracks = [36, 59, 82, 105]
    names = [r"$a$", r"$\bar a$", r"$b$", r"$\bar b$"]
    colors = [TEAL, TEAL, RUST, RUST]
    order = list(range(4))
    x0 = 261
    for i, y in enumerate(tracks):
        text(fig, 246, y, names[i], 9, color=colors[i])
    for step, j in enumerate((1, 0, 2, 1)):
        x = x0 + 43 * step
        for i in range(4):
            k = i + 1 if i == j else i - 1 if i == j + 1 else i
            edge((x, tracks[i]), (x + 43, tracks[k]), colors[order[i]])
        y = (tracks[j] + tracks[j + 1]) / 2
        node(x + 21.5, y, "s", PLUM)
        text(
            fig,
            x + 21.5,
            y - 9,
            r"$\bar p$" if step in (0, 3) else r"$p$",
            8.7,
            color=PLUM,
        )
        order[j], order[j + 1] = order[j + 1], order[j]
    for i, j in enumerate(order):
        text(fig, 448, tracks[i], names[j], 9, color=colors[j])
    text(fig, 348, 132, r"Slice $s=1$     ·     $p=a\oplus b$", 8.1, color=GREY)
    save(fig, "paired-wires", "Selector slice and the four ordinary wire swaps")


if __name__ == "__main__":
    phase()
    diagrams()
    selector()
