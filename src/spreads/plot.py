"""Density thresholds and the two binary rank-nine spreads."""

from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(ROOT), str(ROOT / "src")]
from print_style import BLUE, RED, canvas, panel, export  # noqa: E402
from src.spreads.binary import Span, exceptional, field_spread  # noqa: E402
from src.spreads.bounds import counts  # noqa: E402


def plot():
    figure = canvas(61)
    a = panel(figure, "a", 16, 5, 65, 42, 1)
    b = panel(figure, "b", 107, 5, 69, 42, 91)
    sizes = [2, 3, 4, 5, 7, 8, 9, 11, 13, 16]
    data = [counts(q, 3) for q in sizes]
    a.set(
        xlim=(1.5, 16.5),
        xticks=[2, 4, 6, 8, 10, 12, 14, 16],
        ylim=(0, 100),
        yticks=range(0, 101, 20),
        xlabel=r"Field order $q$",
        ylabel="Fraction of a full spread (%)",
    )
    for key, name, color, marker in [
        (
            "sufficient_for_unique_completion_in_2d_at_square_rank",
            "Sufficient for completion at rank 9",
            RED,
            "s",
        ),
        ("force_rank_from", "Forces rank of at least 9", BLUE, "o"),
    ]:
        a.plot(
            sizes,
            [100 * row[key] / row["full_spread"] for row in data],
            label=name,
            color=color,
            marker=marker,
            ms=3,
            lw=1,
        )
    a.legend(loc="upper right", borderaxespad=0.15)
    ticks = [5, 7, 9, 11, 13, 15]
    b.set(
        xlim=(4, 16),
        xticks=ticks,
        ylim=(0, 340),
        yticks=[0, 75, 150, 225, 300],
        xlabel="Lines in the hyperplane section",
        ylabel="Number of hyperplanes",
    )
    for lines, shift, color, name in [
        (field_spread(3), -0.38, BLUE, "Field spread"),
        (exceptional(), 0.38, RED, "Sheared spread"),
    ]:
        freq = Span(lines, 6).sections()
        b.bar(
            [x + shift for x in ticks],
            [freq[x] for x in ticks],
            width=0.72,
            facecolor=color,
            label=name,
            linewidth=0,
        )
    b.legend(loc="upper center", borderaxespad=0.1, ncol=2)
    b.text(15.38, 26, "16", ha="center", va="bottom", fontsize=6)
    export(
        figure,
        "spread-rank",
        "Rank and completion thresholds and binary hyperplane sections",
    )


if __name__ == "__main__":
    plot()
