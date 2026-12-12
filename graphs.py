"""Check the grid witnesses and reproduce both figures with the standard library."""

from html import escape
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parent

INK = '#132e42'
MUTED = '#496273'
TEAL = '#006e66'
GOLD = '#b84617'
PALE = '#b4c7cf'
GRID = '#dce4e5'
PAPER = '#fbfcfa'


class Figure:
    def __init__(self, title, caption, height):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img" aria-labelledby="title description">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="description">{escape(caption)}</desc>',
            f'<rect width="1120" height="{height}" rx="16" fill="{PAPER}"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(42, 48, title, 26, INK, weight=700)
        self.text(42, 80, caption, 17, MUTED)

    def text(self, x, y, label, size=15, color=MUTED, anchor='start', weight=400):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" text-anchor="{anchor}" font-weight="{weight}" fill="{color}">{escape(str(label))}</text>')

    def line(self, x, y, x1, y1, color, width=1):
        self.items.append(f'<path d="M{x:.2f},{y:.2f} L{x1:.2f},{y1:.2f}" fill="none" stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    def mark(self, x, y, color, kind, r):
        if kind == 'circle':
            self.items.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')
        else:
            self.items.append(f'<path d="M{x:.2f},{y-r:.2f} l{r},{r} l-{r},{r} l-{r},-{r} Z" fill="{color}" stroke="{PAPER}" stroke-width="1"/>')

    def finish(self, filename):
        (ROOT / 'figures' / filename).write_text(
            '\n'.join(self.items + ['</g>', '</svg>', '']), encoding='utf-8')


def cell(f, x, y, w, h, color):
    f.items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="5" fill="{color}"/>')


def grid(d, b):
    """Two color classes, with b labeled copies of each row and column."""
    return {(c, i, j): frozenset((i, k) if c == 0 else (k, i) for k in range(d))
            for c in (0, 1) for i in range(d) for j in range(b)}


def verify(d, b):
    edges = grid(d, b)
    assert all(len(e) == d for e in edges.values())
    rows, cols = [[e for (c, _, _), e in edges.items() if c == t] for t in (0, 1)]
    assert all(len(r & c) == 1 for r in rows for c in cols)
    vertices = set(product(range(d), repeat=2))
    for removed in [None, 0, 1]:
        chosen = rows if removed != 0 else cols
        assert len(chosen) == d*b
        assert all(sum(v in e for e in chosen) == b for v in vertices)
        if b == 1:
            assert all(x.isdisjoint(y) for x, y in combinations(chosen, 2))
    return len(rows)


def board(f, cx, cy, rows, cols):
    for i in (-1, 0, 1):
        x, y = cx+62*i, cy+62*i
        if rows:
            f.line(cx-89, y, cx+89, y, TEAL, 11)
        if cols:
            f.line(x, cy-89, x, cy+89, GOLD, 11)
    for i, j in product(range(-1, 2), repeat=2):
        f.mark(cx+62*i, cy+62*j, INK, 'circle', 8)


def example():
    assert verify(3, 1) == 3
    f = Figure('One rainbow edge, three surviving disjoint edges',
               'Rows form one color class. Columns form the other. The nine points are the vertices of a 3 × 3 board.', 474)
    for i, (title, label, rows, cols) in enumerate([
            ('Both colors', 'Every row meets every column.', True, True),
            ('Delete the columns', 'Three disjoint rows remain.', True, False),
            ('Delete the rows', 'Three disjoint columns remain.', False, True)]):
        cx = 210+350*i
        if i:
            f.line(cx-175, 118, cx-175, 415, GRID)
        f.text(cx, 142, title, 19, INK, 'middle', 700)
        board(f, cx, 268, rows, cols)
        f.text(cx, 405, label, 16, MUTED, 'middle')
    f.line(42, 428, 1078, 428, GRID)
    f.text(560, 457, 'Deleting either color leaves a matching of size 3. No smaller universal factor works for triples.', 16, INK, 'middle')
    f.finish('board.svg')


def loads():
    f = Figure('The same construction reaches the capacity bound',
               'Repeat each row and column b times. After deleting one color, every vertex lies in exactly b remaining edges.', 528)
    x = lambda d: 105+(d-1)*106
    y = lambda n: 424-12*n
    for v in range(0, 25, 4):
        f.line(105, y(v), 847, y(v), GRID)
        f.text(87, y(v)+6, v, 16, anchor='end')
    f.text(105, 116, 'Surviving edges', 16, INK, weight=700)
    for d in range(1, 9):
        f.text(x(d), 454, d, 16, anchor='middle')
    for b, color, kind in [(3, GOLD, 'circle'), (2, INK, 'diamond'), (1, TEAL, 'circle')]:
        pts = [(x(d), y(verify(d, b))) for d in range(1, 9)]
        for a, end in zip(pts, pts[1:]):
            f.line(*a, *end, color, 3)
        for point in pts:
            f.mark(*point, color, kind, 5)
        f.text(876, pts[-1][1]+6, f'b = {b}   ·   {8*b} edges', 17, color, weight=700)
    f.text(476, 497, 'Rank d, the number of vertices per edge', 17, INK, 'middle', 700)
    f.finish('capacity.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    example()
    loads()
