"""The exact example and the scalar threshold of the cubic error estimate."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
sys.path.insert(0, str(ROOT / "src"))
from print_style import BLUE, RED, GREEN, GUIDE, canvas, panel, export  # noqa: E402
from benchmarks.testing.cases import residual_sequence  # noqa: E402


def plot():
    fig = canvas(61)
    left = panel(fig, "a", 16, 5, 68, 42, 1)
    right = panel(fig, "b", 107, 5, 68, 42, 91)
    left.set(
        xlim=(-0.4, 16.4),
        xticks=range(0, 17, 2),
        ylim=(-1.08, 1.08),
        yticks=(-1, -0.5, 0, 0.5, 1),
        yticklabels=("−1", "−0.5", "0", "0.5", "1"),
        xlabel=r"Number of substitutions $j$",
        ylabel="Prediction times target sign",
    )
    xs, direct, residual = zip(*residual_sequence(16))
    left.axhline(0, **GUIDE)
    left.plot(
        xs, residual, marker="o", ms=2.8, lw=0.95, color=BLUE, label="Cubic correction"
    )
    left.plot(
        xs, direct, marker="s", ms=2.7, lw=0.95, color=RED, label="Direct substitution"
    )
    left.legend(loc="center right", bbox_to_anchor=(1, 0.365), borderaxespad=0.3)
    right.set(
        xlim=(0, 0.8),
        ylim=(0, 1),
        yticks=[j / 5 for j in range(6)],
        xticks=[j / 5 for j in range(5)],
        xticklabels=("0", "0.2", "0.4", "0.6", "0.8"),
        yticklabels=("0", "0.2", "0.4", "0.6", "0.8", "1"),
        xlabel=r"Current error bound $r$",
        ylabel="Next error bound",
    )
    xs = [i / 500 for i in range(401)]
    for e, color, label in (
        (1 / 3, RED, "1/3"),
        (1 / 4, BLUE, "1/4"),
        (1 / 8, GREEN, "1/8"),
    ):
        right.plot(
            xs,
            [(e + x**3) / (1 - e) for x in xs],
            color=color,
            label=rf"$\varepsilon={label}$",
        )
    right.plot(xs, xs, **GUIDE, label="No change")
    right.plot([0.5], [0.5], marker="o", ms=3.5, color=BLUE)
    right.legend(loc="upper left", ncol=2, borderaxespad=0.3)
    export(fig, "cubic-correction", "Repeated substitution and the scalar error bound")


if __name__ == "__main__":
    plot()
