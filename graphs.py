"""Reproduce both illustrations using Python and the natural logarithm."""

from html import escape
from math import exp, isclose, log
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


def trace(f, points, color):
    path = ' '.join(('M' if i == 0 else 'L') + f'{x:.2f},{y:.2f}'
                    for i, (x, y) in enumerate(points))
    f.items.append(f'<path d="{path}" fill="none" stroke="{color}" stroke-width="3.2" stroke-linecap="round"/>')


def crossing():
    # A = 4, B = 2 and e = 1/2. With x = sqrt(log N),
    # uniform validity is equivalent to c*x + log 2 <= x/2.
    f = Figure('The endpoint coefficient misses by a factor of two',
               'Take A = 4, B = 2 and e = 1/2. The proposed density cutoff must meet or exceed the exact threshold.', 564)
    x = lambda t: 113+715*(t-2)/6
    y = lambda v: 446-374*v
    for i in range(5):
        f.line(113, y(i/5), 828, y(i/5), GRID)
        f.text(96, y(i/5)+5, f'{20*i}%', 16, anchor='end')
    f.text(113, 120, 'Density s / N', 16, INK, weight=700)
    for t in range(2, 9):
        f.text(x(t), 475, t, 16, anchor='middle')
    for fn, color, label, off in [
            (lambda t: exp(-t/4), TEAL, 'c = 1/4', -25),
            (lambda t: 2*exp(-t/2), INK, 'Exact threshold', -16),
            (lambda t: exp(-t/2), GOLD, 'c = 1/2', 17)]:
        trace(f, [(x(t), y(fn(t))) for t in (2+i/40 for i in range(241))], color)
        f.line(829, y(fn(8)), 871, y(fn(8))+off, color, 1.5)
        f.text(882, y(fn(8))+off+6, label, 17, color, weight=700)
    threshold = 4*log(2)
    assert isclose(exp(-threshold/4), 2*exp(-threshold/2))
    t = x(threshold)
    f.mark(t, y(.5), INK, 'circle', 6)
    f.line(t+6, y(.5)-5, t+60, y(.5)-58, INK)
    f.text(t+69, y(.5)-56, 'The cutoffs meet at 50%', 17, INK, weight=700)
    f.text(471, 510, 'Square root of log N', 17, INK, 'middle', 700)
    f.text(42, 545, 'The orange curve stays at half the exact threshold. The green curve works from the marked crossing onward.', 15)
    f.finish('crossing.svg')


def coefficients():
    # Use x = (log N)^(1/4). The admissible coefficient at fixed N
    # is bounded above by (x²/2 - log 2) / x^(4e).
    f = Figure('Which coefficients eventually work?',
               'For A = 4 and B = 2 each curve is the largest valid c at that size. Smaller positive coefficients work too.', 562)
    x = lambda t: 108+650*(t-1.25)/3.75
    y = lambda v: 439-124*v
    for i in range(6):
        f.line(108, y(i/2), 758, y(i/2), GRID)
        f.text(92, y(i/2)+6, f'{i/2:g}', 16, anchor='end')
    for t in (1.25, 2, 3, 4, 5):
        f.text(x(t), 468, f'{t:g}', 16, anchor='middle')
    f.text(108, 112, 'Maximum c', 16, INK, weight=700)
    for power, color, label, dest in [(1, TEAL, 'e = 1/4   ·   grows without bound', 165),
                                       (2, INK, 'e = 1/2   ·   tends to 1/2', 360),
                                       (3, GOLD, 'e = 3/4   ·   tends to 0', 439)]:
        values = []
        for i in range(301):
            t = 1.25+i/80
            c = (.5*t*t - log(2))/t**power
            assert c > 0
            assert isclose(c*t**power + log(2), .5*t*t)
            values.append((x(t), y(c)))
        trace(f, values, color)
        f.line(*values[-1], 801, dest-5, color, 1.5)
        f.text(814, dest, label, 16, color, weight=700)
    f.text(433, 506, 'Fourth root of log N', 17, INK, 'middle', 700)
    f.text(42, 543, 'At e = 1/2 the maximum approaches 1/2 from below. The coefficient 1/2 itself never works.', 15)
    f.finish('coefficients.svg')


if __name__ == '__main__':
    (ROOT / 'figures').mkdir(exist_ok=True)
    crossing()
    coefficients()
