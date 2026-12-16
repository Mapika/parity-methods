"""Print settings shared by the new parity papers.

The public scripts work with matplotlib alone. Geometry is specified in mm
and letters, label sizes and stroke widths in printer's points.
"""

from pathlib import Path

from matplotlib import font_manager, pyplot as plt
from matplotlib.text import Text

INK = "#000000"
BLUE = "#0072B2"
RED = "#C0392B"
GREEN = "#009E73"
PURPLE = "#CC79A7"
GREY = "#BDBDBD"
GUIDE = dict(color=INK, lw=0.55, ls=(0, (2.2, 1.8)), zorder=1)
WIDTH = 180


def canvas(height):
    """Fixed double column and editable sans type, including mathematical text."""
    names = font_manager.get_font_names()
    font = next(
        (
            name
            for name in ("Liberation Sans", "Arial", "Nimbus Sans", "Helvetica")
            if name in names
        ),
        None,
    )
    if font is None:
        raise RuntimeError("Install Liberation Sans or an Arial-compatible sans font.")
    plt.rcdefaults()
    settings = {
        "font.family": font,
        "font.size": 7,
        "text.color": INK,
        "axes.linewidth": 0.6,
        "axes.labelpad": 4.5,
        "axes.labelsize": 7,
        "axes.spines.top": False,
        "axes.spines.right": False,
        "legend.frameon": False,
        "legend.fontsize": 6,
        "legend.handlelength": 1.5,
        "legend.handletextpad": 0.5,
        "legend.columnspacing": 1.3,
        "legend.labelspacing": 0.4,
        "lines.linewidth": 1.1,
        "lines.markersize": 3.2,
        "lines.markeredgewidth": 0.5,
        "lines.solid_capstyle": "butt",
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
        "svg.fonttype": "none",
        "svg.hashsalt": "parity-methods",
        "path.simplify": False,
        "mathtext.fontset": "custom",
        "mathtext.fallback": None,
        "mathtext.it": f"{font}:italic",
        "mathtext.bf": f"{font}:bold",
        "mathtext.cal": f"{font}:italic",
        "mathtext.rm": font,
        "mathtext.tt": font,
        "mathtext.sf": font,
    }
    for dim in ("x", "y"):
        for key, value in (
            ("labelsize", 6),
            ("major.size", 2.5),
            ("major.width", 0.6),
            ("major.pad", 2.5),
            ("direction", "out"),
        ):
            settings[f"{dim}tick.{key}"] = value
    plt.rcParams.update(settings)
    return plt.figure(figsize=(WIDTH / 25.4, height / 25.4), dpi=144)


def panel(fig, name, left, top, width, height, margin, baseline=4):
    """Place a panel and its letter relative to the upper left of the sheet."""
    mm = fig.get_figheight() * 25.4
    ax = fig.add_axes(
        [left / WIDTH, 1 - (top + height) / mm, width / WIDTH, height / mm]
    )
    ax.text(
        (margin - left) / width,
        1 + (top - baseline) / height,
        name,
        transform=ax.transAxes,
        ha="left",
        va="baseline",
        weight="bold",
        size=8,
        gid="_panel_letter",
        clip_on=False,
    )
    return ax


def export(fig, stem, title):
    """Reject missing type or clipped labels before making the three formats."""
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for artist in fig.findobj(Text):
        if not artist.get_visible() or not artist.get_text():
            continue
        box = artist.get_window_extent(renderer)
        if (
            box.width
            and box.height
            and not all(fig.bbox.contains(*p) for p in box.get_points())
        ):
            raise ValueError(f"{stem}: outside canvas: {artist.get_text()!r}")
    info = {
        "Title": title,
        "Author": "Mark Marosi",
        "CreationDate": None,
        "ModDate": None,
    }
    target = Path(stem)
    target.parent.mkdir(parents=True, exist_ok=True)
    fig.savefig(target.with_suffix(".pdf"), metadata=info)
    fig.savefig(target.with_suffix(".svg"), metadata={"Title": title, "Date": None})
    fig.savefig(target.with_suffix(".png"), dpi=400)
    plt.close(fig)
