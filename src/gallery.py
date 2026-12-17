"""Assemble the committed figures with the captions from their manuscripts."""
from pathlib import Path
import re

ORDER = ('two-query-walk', 'spread-rank', 'query-counts', 'odd-queries', 'cubic-correction', 'entropy-gain', 'repair-spectrum', 'repair-packets', 'transition', 'parity-routes', 'paired-wires', 'codefig', 'mixfig', 'threshold', 'pauli', 'recovery')
PREAMBLE = r"""\documentclass[11pt]{article}
\usepackage[T1]{fontenc}
\usepackage[letterpaper,margin=1in]{geometry}
\usepackage{lmodern,graphicx,mathtools,amssymb,microtype,caption}
\usepackage[active,tightpage]{preview}
\renewcommand\PreviewBorder{22pt}
\newcommand{\ii}{\mathrm{i}}
\pdfinfo{/Title (Parity Methods - Figures)/Author (Mark Marosi)}
\pdfinfoomitdate=1
\pdftrailerid{}
\pdfsuppressptexinfo=15
\begin{document}
"""


def plates():
    result = {}
    for section in sorted(Path('preprints').glob('*/build/sections/*.tex')):
        source = section.read_text()
        root = section.parents[1]
        for body in re.findall(r'\\begin{figure}.*?\\end{figure}', source, re.S):
            art = root / re.search(r'\\includegraphics(?:\[.*?\])?{(.*?)}', body)[1]
            caption = re.search(r'\\caption{(.*)}\s*\\label', body, re.S)[1]
            style = next(line for line in (root/'main.tex').read_text().splitlines()
                         if line.startswith(r'\captionsetup[figure]'))
            if not art.is_file() or art.stem in result:
                raise ValueError(f'Missing or duplicate artwork in {section}: {art}')
            result[art.stem] = rf"""
\begin{{preview}}
\begin{{minipage}}{{6.5in}}
{style}
\includegraphics[width=\linewidth]{{{art.as_posix()}}}\par
\captionof{{figure}}{{{caption}}}
\end{{minipage}}
\end{{preview}}
"""
    if set(ORDER) != set(result):
        raise ValueError(f'Update gallery order for {set(ORDER) ^ set(result)}')
    return ''.join(result[name] for name in ORDER)


if __name__ == '__main__':
    target = Path('build/figures/gallery.tex')
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(PREAMBLE + plates() + '\\end{document}\n')
