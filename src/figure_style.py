"""Common print settings and primitives for the mathematical preprints.

Coordinates are PostScript points from the upper left of a 6.5 inch figure.
Artwork is placed at 100% in the one-column manuscripts. All plotted data,
including the discrete matrices, remain vector objects in the PDF.
"""
from pathlib import Path

import numpy as np
from matplotlib import colors, font_manager, pyplot as plt
from matplotlib.text import Text
from matplotlib.ticker import FixedLocator, LogFormatterMathtext, NullLocator

W = 468
BLACK, GREY, PALE = '#191e23', '#606b74', '#c4cbd0'
TEAL, BLUE, RUST, PLUM = '#08756e', '#214d85', '#bc4d24', '#76519a'
SEA = colors.LinearSegmentedColormap.from_list(
    'parents', [(0, '#ffffff'), (.025, '#cbe7e3'), (.1, '#a2d8d1'), (.29, '#57b7ac'),
                (.53, '#08756e'), (1, '#132f59')])
DASH = (0, (3, 2))
DOT = (0, (1.3, 1.7))
TYPE = next(s for s in ('Liberation Sans', 'Arial', 'DejaVu Sans')
            if s in font_manager.get_font_names())


def canvas(height):
    plt.rcParams.update({
        'font.family': TYPE, 'font.size': 8, 'axes.labelsize': 8.5,
        'axes.linewidth': .62, 'axes.labelpad': 3.2, 'axes.edgecolor': BLACK,
        'axes.spines.top': False, 'axes.spines.right': False, 'axes.grid': False,
        'axes.labelcolor': BLACK, 'text.color': BLACK, 'figure.facecolor': 'white',
        'axes.facecolor': 'white', 'axes.formatter.use_mathtext': True,
        'axes.unicode_minus': True, 'axes.axisbelow': True,
        'xtick.color': BLACK, 'ytick.color': BLACK,
        'xtick.labelsize': 7.5, 'ytick.labelsize': 7.5,
        'xtick.major.size': 2.4, 'ytick.major.size': 2.4,
        'xtick.major.pad': 2.6, 'ytick.major.pad': 2.6,
        'xtick.major.width': .58, 'ytick.major.width': .58,
        'xtick.direction': 'out', 'ytick.direction': 'out',
        'lines.linewidth': 1.05, 'lines.markersize': 3.4,
        'lines.solid_capstyle': 'round', 'lines.markeredgewidth': .6,
        'legend.frameon': False, 'legend.fontsize': 7.55,
        'legend.borderaxespad': .3, 'legend.handlelength': 1.65,
        'legend.handletextpad': .5, 'legend.columnspacing': 1.25,
        'legend.labelspacing': .38, 'legend.borderpad': 0,
        'mathtext.fontset': 'custom', 'mathtext.rm': TYPE,
        'mathtext.it': TYPE+':italic', 'mathtext.bf': TYPE+':bold',
        'mathtext.sf': TYPE, 'mathtext.cal': 'STIXGeneral:italic',
        'mathtext.tt': 'DejaVu Sans Mono', 'mathtext.fallback': 'stixsans',
        'pdf.fonttype': 42, 'ps.fonttype': 42, 'svg.fonttype': 'none',
        'svg.hashsalt': 'parity-methods', 'savefig.transparent': False,
        'path.simplify': False,
    })
    return plt.figure(figsize=(W/72, height/72), dpi=144)


def axes(fig, left, top, width, height):
    h = fig.get_figheight()*72
    return fig.add_axes([left/W, 1-(top+height)/h, width/W, height/h])


def text(fig, x, y, label, size=7.8, color=BLACK, ha='center', **kw):
    return fig.text(x/W, 1-y/(fig.get_figheight()*72), label,
                    fontsize=size, color=color, ha=ha, va='center', **kw)


def letter(fig, x, y, label):
    text(fig, x, y, label, size=10.4, weight='bold', ha='left')


def logaxis(ax, dim, exponents, limits):
    axis = getattr(ax, dim+'axis')
    getattr(ax, 'set_'+dim+'scale')('log')
    getattr(ax, 'set_'+dim+'lim')(*limits)
    axis.set_major_locator(FixedLocator(np.power(10., exponents)))
    axis.set_major_formatter(LogFormatterMathtext())
    axis.set_minor_locator(NullLocator())


def matrix(ax, values, cmap, vmax=1., grid=.35, frame=.55):
    """Render a cell matrix as polygons with shared, unshifted edges."""
    ny, nx = values.shape
    ax.pcolormesh(values, cmap=cmap, vmin=0, vmax=vmax, shading='flat',
                  edgecolors='none', antialiased=False, snap=False)
    if grid:
        ax.vlines(np.arange(1, nx), 0, ny, color='#d7dee2', lw=grid)
        ax.hlines(np.arange(1, ny), 0, nx, color='#d7dee2', lw=grid)
    ax.set(xlim=(0,nx), ylim=(ny,0), xticks=[], yticks=[])
    for spine in ax.spines.values():
        spine.set_visible(True)
        spine.set_linewidth(frame)


def read(name):
    return np.genfromtxt(name+'.csv', names=True, delimiter=',', dtype=None,
                         encoding='utf-8', autostrip=True)


def save(fig, target, title):
    # Check every visible label against the fixed print box before export.
    fig.canvas.draw()
    renderer = fig.canvas.get_renderer()
    for item in fig.findobj(Text):
        if not item.get_visible() or not item.get_text():
            continue
        bb = item.get_window_extent(renderer)
        if bb.width and bb.height and not all(fig.bbox.contains(*p) for p in bb.get_points()):
            raise ValueError(f"{target}: label outside figure: {item.get_text()!r}")
    base = Path(target)
    base.parent.mkdir(parents=True, exist_ok=True)
    metadata = {'Title': title, 'Creator': 'Parity Methods', 'CreationDate': None,
                'ModDate': None}
    fig.savefig(base.with_suffix('.pdf'), metadata=metadata)
    fig.savefig(base.with_suffix('.png'), dpi=400)
    fig.savefig(base.with_suffix('.svg'), metadata={'Title': title, 'Date': None})
    plt.close(fig)
