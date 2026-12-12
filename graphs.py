"""Recompute the finite examples by trial division and modular exponentiation."""

from html import escape
from math import isqrt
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


def is_prime(q):
    return q > 1 and all(q % d for d in range(2, isqrt(q)+1))


def valid(k, m):
    return pow(k, m+1, m) == m-1


def order(k, m):
    return next(t for t in range(1, m+1) if pow(k, t, m) == 1)


def candidates():
    k, m = 8, 377
    assert valid(k, 13) and valid(k, m) and m == 13*29
    d = order(k, m)
    qs = [q for q in range(30, 2501) if pow(k, m+1, q) == q-1 and is_prime(q)]
    assert d == 28 and qs == [37, 109, 113, 757, 1429, 2269]
    f = Figure('Which primes extend 377 for base 8?',
               'All six candidates divide 8³⁷⁸ + 1. Only those with q − 1 divisible by 28 give another solution.', 506)
    for x, label, anchor in [(50, 'Prime q', 'start'), (227, '(q − 1) mod 28', 'middle'),
                              (542, 'Order of 8 mod q', 'middle'), (785, '377 × q', 'end'),
                              (904, 'Solution?', 'start')]:
        f.text(x, 135, label, 17, INK, anchor, 700)
    for i, q in enumerate(qs):
        n = m*q
        r = (q-1) % d
        assert valid(k, n) == (r == 0) and m % q != 0
        y = 172 + 44*i
        color = TEAL if r == 0 else GOLD
        f.line(46, y-25, 1074, y-25, GRID)
        f.text(50, y+5, f'{q:,}', 17, INK, weight=700)
        f.line(166, y, 376, y, GRID, 4)
        f.line(166, y, 166+7.5*r, y, color, 4)
        f.mark(166+7.5*r, y, color, 'circle' if r == 0 else 'diamond', 7)
        f.text(182+7.5*r, y+6, str(r), 17, color, weight=700)
        t = order(k, q)
        f.text(542, y+6, str(t), 17, INK, 'middle', 700 if t == 2*(m+1) else 400)
        f.text(785, y+6, f'{n:,}', 17, INK, 'end')
        f.text(904, y+6, 'Yes' if not r else 'No', 17, color, weight=700)
    f.line(46, 424, 1074, 424, GRID)
    f.text(48, 461, 'All candidate primes with 29 < q ≤ 2,500. Only 2,269 attains the full order 756 in this range.', 17)
    f.finish('candidates.svg')


def spectrum():
    f = Figure('Which powers of two divide a solution?',
               'Each entry counts solutions with exactly e factors of 2 among 1 ≤ m ≤ 10,000. A dash means impossible for every m.', 540)
    for k in range(2, 17):
        x = 172 + 60*(k-2)
        f.text(x+26, 132, str(k), 17, INK, 'middle', 700)
        hist = [0]*5
        for m in range(1, 10001):
            if valid(k, m):
                e = (m & -m).bit_length()-1
                assert (k+1) % 2**e == 0
                hist[e] += 1
        for e, count in enumerate(hist):
            y = 155 + 56*e
            feasible = (k+1) % 2**e == 0
            assert bool(count) == feasible
            cell(f, x, y, 52, 48, TEAL if feasible else '#e6ecee')
            f.text(x+26, y+31, str(count) if feasible else '–', 17, PAPER if feasible else MUTED, 'middle', 700)
    f.text(42, 132, 'Base k', 17, INK, weight=700)
    for e in range(5):
        f.text(42, 186+56*e, f'e = {e}', 17, INK, weight=700)
    f.text(42, 475, 'Teal cells recur infinitely often by the theorem. The counts show only the finite search.', 18, TEAL, weight=700)
    f.text(42, 506, 'For k = 15 all five exponents occur because k + 1 = 16. For even k, every solution is odd.', 17)
    f.finish('spectrum.svg')


if __name__ == '__main__':
    candidates()
    spectrum()
