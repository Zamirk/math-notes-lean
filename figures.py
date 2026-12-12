"""Generate exact exclusion counts, their plot, and a table of Lucas residues."""
import csv
from html import escape
from math import prod, log10
from pathlib import Path
from search import WITNESS, verify

OUT = Path(__file__).parent / "figures"
NAVY, MUTED, TEAL, CLAY = "#162c44", "#4b6479", "#007669", "#b44120"


def save_csv(stem, header, rows):
    with (OUT / f"{stem}.csv").open("w", newline="", encoding="utf-8") as file:
        w = csv.writer(file, lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def excluded(factors):
    """Count numbers excluded for the first time at each successive prime."""
    n = prod(factors)
    left = n
    result = []
    for factor in factors:
        assert left % factor == 0
        count = left // factor
        left -= count
        result.append((n, factor, count, left))
    assert left == prod(p - 1 for p in factors)
    return result


def lucas(prime):
    factors = [2, 2, 2, 5, 19, 19, 47, 73, 1013]
    assert prod(factors) == prime - 1
    rows = []
    for q in [1, *sorted(set(factors))]:
        exp = (prime - 1) // q
        res = pow(3, exp, prime)
        assert (res == 1) == (q == 1)
        rows.append((q, exp, res))
    save_csv("lucas", ("divisor", "exponent", "residue_mod_50187707321"), rows)


def plot(left, right):
    s = ['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="574" viewBox="0 0 1120 574" role="img">',
         '<title>Six extra inputs, six extra exclusions</title>',
         '<desc>Counts of newly excluded multiples for each prime, plotted on a logarithmic scale. The two totals differ by six.</desc>',
         '<rect width="1120" height="574" rx="14" fill="#f7fafb"/>']

    def label(x, y, value, size=17, fill=MUTED, weight=400, anchor="start"):
        s.append(f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="Arial,Helvetica,sans-serif" '
                 f'font-size="{size}" fill="{fill}" font-weight="{weight}">{escape(str(value))}</text>')

    def line(x1, y1, x2, y2, color="#dbe4eb", width=1):
        s.append(f'<line x1="{x1}" x2="{x2}" y1="{y1}" y2="{y2}" stroke="{color}" stroke-width="{width}"/>')

    label(44, 49, "Six extra inputs, six extra exclusions", 31, NAVY, 700)
    label(44, 82, "Each row counts multiples eliminated by a prime after removing multiples of the earlier primes.", 19)
    label(44, 129, "Input", 16, NAVY, 700)
    label(274, 129, "Prime", 16, NAVY, 700, "end")
    label(320, 129, "New exclusions  ·  logarithmic scale", 16, NAVY, 700)
    label(1069, 129, "Exact count", 16, NAVY, 700, "end")
    line(44, 144, 1070, 144)
    for exponent, tick in [(2, "100"), (4, "10,000"), (6, "1 million"), (8, "100 million"), (10, "10 billion")]:
        x = 320 + exponent * 49
        label(x, 450, tick, 15, anchor="middle")
        line(x, 154, x, 424)
    for i, (_, prime, count, _) in enumerate(left + right):
        cy = 173 + i * 44 + (12 if i >= 4 else 0)
        color = TEAL if i < 4 else CLAY
        if i in (0, 4):
            label(44, cy + 6, "m" if i == 0 else "m + 6", 20, color, 700)
        x = round(320 + log10(count) * 49, 3)
        label(274, cy + 6, f"{prime:,}", 18, NAVY, 400, "end")
        line(320, cy, x, cy, color, 3)
        s.append(f'<circle cx="{x}" cy="{cy}" r="6.5" fill="{color}"/>')
        label(1069, cy + 6, f"{count:,}", 18, color, 700, "end")
    line(44, 333, 1070, 333)
    line(44, 474, 1070, 474)
    for i, group in enumerate([left, right]):
        y = 510 + i * 35
        n = group[0][0]
        loss = sum(row[2] for row in group)
        label(44, y, "m" if i == 0 else "m + 6", 20, TEAL if i == 0 else CLAY, 700)
        label(140, y, f"{n:,}   −   {loss:,}   =   {n - loss:,}", 21, NAVY, 600)
    (OUT / "exclusions.svg").write_text("\n".join(s + ["</svg>", ""]), encoding="utf-8")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    verify(WITNESS)
    p, q, r, s, u, v = WITNESS
    left, right = excluded([q, r, s, v]), excluded([p, u])
    assert left[-1][-1] == right[-1][-1]
    save_csv("exclusions", ("input", "prime", "new_exclusions", "remaining"), left + right)
    lucas(u)
    plot(left, right)
