"""Reproduce the exact minimum counts and the binary pairing diagram with Python 3.10+."""

import ast
import csv
from functools import cache
from html import escape
from itertools import combinations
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


def terms_through(limit):
    """Enumerate all allowed values in the requested interval, with no duplicates."""
    bits = limit.bit_length()
    return sorted({x for j in range(bits) for k in range((bits+1)//2)
                   if (x := 2**j + 4**k) <= limit})


def incomparable(xs):
    return all(x % y and y % x for x, y in combinations(xs, 2))


def minima(limit):
    """Visit each divisibility antichain of total at most limit exactly once."""
    best = {}
    terms = terms_through(limit)

    def visit(total, partial, remaining):
        if total not in best or len(partial) < len(best[total]):
            best[total] = partial
        for i, x in enumerate(remaining):
            if total+x > limit:
                break
            # The terms increase, so only a multiple of x can conflict with x.
            visit(total+x, partial+(x,), [y for y in remaining[i+1:] if y % x])

    visit(0, (), terms)
    # Independent check by cardinality, without any pruning by divisibility.
    by_count = {}
    for count in range(max(map(len, best.values()))+1):
        for trial in combinations(terms, count):
            if sum(trial) <= limit and incomparable(trial):
                by_count.setdefault(sum(trial), count)
    assert {n: len(xs) for n, xs in best.items()} == by_count
    assert set(range(limit+1)) - best.keys() == {1, 4}
    return best


def decimal_limit(n):
    """The greatest integer k with 10^k ≤ n³, evaluated exactly."""
    return len(str(n**3))-1


def mersenne(r):
    """Witness from Mersenne.lean. The inner block can have zero bits."""
    if r % 2 == 0:
        return [2**(r-1-i) + 2**i for i in range(r//2)]
    if r == 3:
        return [2, 5]
    if r == 5:
        return [5, 9, 17]
    assert r >= 7
    u = 2**(r-3)
    return [4*u+1, u+2, u+4, u+8] + [16*x for x in mersenne(r-7)]


def check_mersenne():
    allowed = set(terms_through(2**64-1))
    for r in range(2, 65):
        xs = mersenne(r)
        assert set(xs) <= allowed and incomparable(xs)
        assert sum(xs) == 2**r-1 and len(xs) == (r+1)//2


@cache
def base_rows():
    """Decode the finite certificate in Antichains.lean."""
    source = (ROOT / 'Antichains.lean').read_text(encoding='utf-8')
    data = source.split('private def codes : Array (List ℕ) := #')[1].split('private def base')[0]
    rows = ast.literal_eval(data.strip())
    assert len(rows) == 224
    return [[2**(t//4) + 4**(t % 4) for t in row] for row in rows]


def reduce_target(n):
    """Split off zero to three odd terms. Divide the remainder by four."""
    assert n >= 224
    u = 1 << ((n//14).bit_length()-1)
    assert 14*u <= n < 28*u
    if n % 4 == 0:
        coeffs = ()
    elif n % 4 == 1:
        coeffs = (8,)
    elif n % 4 == 2:
        coeffs = (4, 8)
    elif n < 15*u+4:
        coeffs = (1, 2, 8)
    elif n < 22*u+4:
        coeffs = (2, 4, 8)
    elif n < 23*u+4:
        coeffs = (1, 2, 16)
    else:
        coeffs = (2, 4, 16)
    odd = [a*u+1 for a in coeffs]
    m, rem = divmod(n-sum(odd), 4)
    assert rem == 0 and 5 <= m < n and all(m < x for x in odd)
    assert (1, 3, 5, 10)[len(odd)]*m <= n
    return m, odd


def represent(n):
    """Construct a valid representation. Zero has the empty representation."""
    if n < 0 or n in (1, 4):
        raise ValueError('This integer has no representation')
    values = []
    factor = 1
    while n >= 224:
        n, odd = reduce_target(n)
        values.extend(factor*x for x in odd)
        factor *= 4
    values.extend(factor*x for x in base_rows()[n])
    return values


def check_representations(limit):
    allowed = set(terms_through(limit))
    for n in range(limit+1):
        if n in (1, 4):
            continue
        xs = represent(n)
        assert sum(xs) == n and set(xs) <= allowed and incomparable(xs)
        if n >= 2:
            assert 2**len(xs) <= n
        if n >= 3:
            assert 10**len(xs) <= n**3
    assert represent(267) == [33, 65, 129, 8, 12, 20]


def save_counts(best):
    with (ROOT / 'figures' / 'minima.csv').open('w', encoding='utf-8', newline='') as out:
        writer = csv.writer(out, lineterminator='\n')
        writer.writerow(['n', 'minimum_count', 'binary_lower_bound', 'decimal_upper_bound', 'one_minimizer'])
        for n in range(3, 128):
            if n not in best:
                writer.writerow([n, 'impossible', '', '', ''])
                continue
            xs = best[n]
            lower = (n.bit_count()+1)//2
            upper = decimal_limit(n)
            assert lower <= len(xs) <= upper
            if ((n+1) & n) == 0:
                assert len(xs) == lower
            writer.writerow([n, len(xs), lower, upper, ' + '.join(map(str, xs))])


def minimum_plot(best):
    f = Figure('How many summands are needed?',
               'Exact minima for targets 3 through 127. The gap at 4 is intentional. No valid set sums to 4.', 512)
    left, right = 78, 1054

    def x(n):
        return left + (n-3)*(right-left)/124

    def y(k):
        return 446-48*k

    f.mark(53, 119, TEAL, 'circle', 6)
    f.text(69, 125, 'Minimum count', 16, INK)
    f.mark(277, 119, GOLD, 'diamond', 8)
    f.text(294, 125, 'Mersenne target', 16, INK)
    f.line(508, 119, 540, 119, INK, 3)
    f.text(554, 125, 'Upper bound in whole terms', 16, INK)
    for k in range(1, 7):
        f.line(left, y(k), right, y(k), GRID)
        f.text(left-19, y(k)+6, k, 16, MUTED, 'end')
    f.line(left, 427, right, 427, PALE)
    for n in [3, 16, 32, 48, 64, 80, 96, 112, 127]:
        f.line(x(n), 427, x(n), 433, PALE)
        f.text(x(n), 455, n, 16, MUTED, 'middle')
    f.text(560, 490, 'Target n', 17, INK, 'middle', 700)
    # Integer breakpoints lie halfway between consecutive sample positions.
    start = left
    for n in range(4, 128):
        before, after = decimal_limit(n-1), decimal_limit(n)
        if after != before:
            boundary = (x(n-1)+x(n))/2
            f.line(start, y(before), boundary, y(before), INK, 2.5)
            f.line(boundary, y(before), boundary, y(after), INK, 2.5)
            start = boundary
    f.line(start, y(decimal_limit(127)), right, y(decimal_limit(127)), INK, 2.5)
    for n in range(3, 128):
        if n == 4:
            continue
        special = ((n+1) & n) == 0
        f.mark(x(n), y(len(best[n])), GOLD if special else TEAL,
               'diamond' if special else 'circle', 6.7 if special else 3.9)
    f.line(x(10)+1, y(3)-8, 201, 242, TEAL, 1.6)
    f.text(209, 246, '10 = 2 + 3 + 5', 17, TEAL, weight=700)
    f.finish('minima.svg')


def pairing_plot():
    r = 10
    xs = mersenne(r)
    assert xs == [513, 258, 132, 72, 48]
    f = Figure('Ten binary places, five summands',
               'Pair the outermost available places. Each row gives one term and each column contributes exactly once.', 524)
    f.text(55, 134, 'Term', 16, MUTED, weight=700)
    f.text(170, 134, 'Two powers', 16, MUTED, weight=700)
    values = [2**i for i in reversed(range(r))]
    centers = [390 + i*73 for i in range(r)]
    for x, value in zip(centers, values):
        f.text(x, 134, value, 16, INK, 'middle', 700)
    f.line(44, 149, 1076, 149, GRID)
    for i, term in enumerate(xs):
        y = 181 + 48*i
        f.text(105, y+6, term, 19, INK, 'end', 700)
        f.text(170, y+6, f'{values[i]} + {values[-1-i]}', 18, MUTED)
        for x, v in zip(centers, values):
            active = bool(v & term)
            color = TEAL if (v.bit_length()-1) % 2 == 0 else GOLD
            cell(f, x-30, y-18, 60, 36, color if active else '#eaf0f0')
            f.text(x, y+6, int(active), 17, PAPER if active else '#778994', 'middle',
                   700 if active else 400)
    f.line(44, 404, 1076, 404, PALE)
    f.text(105, 438, f'{sum(xs):,}', 19, INK, 'end', 700)
    f.text(170, 438, 'Sum', 17, MUTED, weight=700)
    for x, v in zip(centers, values):
        ones = sum(bool(t & v) for t in xs)
        assert ones == 1
        f.text(x, 438, ones, 19, INK, 'middle', 700)
    cell(f, 56, 471, 16, 16, TEAL)
    f.text(83, 485, 'Power of four', 16, INK)
    cell(f, 274, 471, 16, 16, GOLD)
    f.text(301, 485, 'Power of two with odd exponent', 16, INK)
    f.text(1065, 485, 'No carries are needed.', 16, TEAL, 'end', 700)
    f.finish('pairing.svg')


if __name__ == '__main__':
    check_mersenne()
    check_representations(20_000)
    best = minima(127)
    assert best[10] == (2, 3, 5)
    assert all(len(xs) <= len(represent(n)) for n, xs in best.items())
    save_counts(best)
    minimum_plot(best)
    pairing_plot()
    print('Checked exact minima through 127, the recurrence through 20,000 and Mersenne lengths 2 through 64.')
