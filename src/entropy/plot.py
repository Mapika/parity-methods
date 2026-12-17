"""Information per random point and the exact second-moment gap."""

from math import log2
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))
from print_style import BLUE, RED, GUIDE, canvas, panel, export  # noqa: E402
from src.entropy.rank_walk import steps  # noqa: E402


def estimate(j):
    n = 2**48
    if not j:
        return 48
    return log2(1 + (n - 1) * (0.25 - 1 / n) / 3 ** (j - 1))


def plot():
    fig = canvas(58)
    left = panel(fig, "a", 16, 5, 68, 40, 1)
    right = panel(fig, "b", 107, 5, 69, 40, 91)
    left.set(
        xlim=(-0.7, 33.6),
        xticks=range(0, 33, 4),
        ylim=(-1.5, 51),
        yticks=range(0, 51, 10),
        xlabel=r"Previous summands $j$",
        ylabel="Entropy gain (bits)",
    )
    right.set(
        xlim=(-4.65, 2.65),
        xticks=range(-4, 3),
        ylim=(-0.006, 0.2),
        yticks=(0, 0.05, 0.10, 0.15, 0.20),
        yticklabels=("0", "0.05", "0.10", "0.15", "0.20"),
        xlabel=r"Previous summands relative to dimension $j-d$",
        ylabel="Excess over entropy gain (bits)",
    )
    xs = list(range(34))
    left.plot(xs, [estimate(j) for j in xs], **GUIDE, label="Design upper bound")
    for g, color, marker in ((2, BLUE, "o"), (3, RED, "s")):
        d = 48 // g
        rows = list(steps(g, d, max(xs) + 1))
        actual = [rows[j + 1].bits - rows[j].bits for j in xs]
        label = rf"$Q={1 << g},\ d={d}$"
        left.plot(
            xs[: d + 3],
            actual[: d + 3],
            color=color,
            marker=marker,
            ms=2.8,
            lw=0.9,
            markevery=2,
            label=label,
        )
        positions = list(range(-4, 3))
        extras = [log2(1 + float(rows[j + d].tau)) - actual[j + d] for j in positions]
        right.plot(
            positions, extras, marker=marker, color=color, ms=3.3, label=label, lw=0.95
        )
    left.legend(loc="upper right", borderaxespad=0.3)
    right.legend(loc="upper left", borderaxespad=0.3)
    export(
        fig,
        "entropy-gain",
        "Conditional entropy at a fixed length of 2 to the power 48",
    )


if __name__ == "__main__":
    plot()
