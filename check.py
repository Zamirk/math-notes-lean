"""Find all maximizing ratios in bases 3 through 10, using only integers.

Each base has a proposed count to beat. We use it only to prune branches.
The final assertion verifies that an eligible ratio actually reaches it.
The leading zero is a digit. Block lengths are fixed, including for zero.
"""

from collections import Counter, defaultdict
from csv import writer
from itertools import combinations, permutations
from math import factorial, gcd, log10
from pathlib import Path

OUT = Path(__file__).resolve().parent / "figures"
TARGET = {3: 2, 4: 8, 5: 6, 6: 144, 7: 74, 8: 4608, 9: 15552, 10: 230400}


def blocks(base, width):
    """For each subset of digits, list the values of all possible orderings."""
    groups = {}
    for digits in combinations(range(base), width):
        mask = sum(1 << d for d in digits)
        groups[mask] = []
        for word in permutations(digits):
            value = 0
            for d in word:
                value = value * base + d
            groups[mask].append(value)
    return groups


def mask_lookup(groups, size):
    masks = [0] * size
    for mask, group in groups.items():
        for value in group:
            assert masks[value] == 0
            masks[value] = mask
    return masks


def upper_bound(groups, prefix_count, modulus):
    # For a fixed prefix, at most one residue class of suffixes is allowed.
    return prefix_count * sum(max(Counter(x % modulus for x in group).values())
                              for group in groups.values())


def candidates(high, low, full, radix, a, g):
    """Yield y/a for every pandigital y divisible by g*a, each exactly once."""
    modulus = g * a
    for mask, heads in high.items():
        buckets = defaultdict(list)
        for tail in low[full ^ mask]:
            buckets[tail % modulus].append(tail)
        for head in heads:
            first = head * radix
            for tail in buckets.get(-first % modulus, ()):
                yield (first + tail) // a


def solve(b):
    cutoff = TARGET[b]
    # Every word is a multiple of g, by its digit sum modulo b-1.
    g = gcd(b - 1, b * (b - 1) // 2)
    full = (1 << b) - 1
    half = b // 2
    radix = b ** half
    low = blocks(b, half)
    high = low if b % 2 == 0 else blocks(b, b - half)
    lo_mask = mask_lookup(low, radix)
    hi_mask = mask_lookup(high, b ** (b - half))

    # The least width for which one completion per prefix cannot reach cutoff.
    width = next(k for k in range(1, b + 1) if factorial(b) // factorial(k) < cutoff)
    suffixes = low if width == half else blocks(b, width)
    largest_suffix = max(max(s) for s in suffixes.values())
    top = largest_suffix // g
    remaining = list(range(2, top + 1))
    for k, groups in {width: suffixes, half: low}.items():
        remaining = [a for a in remaining
                     if upper_bound(groups, factorial(b - k), g * a) >= cutoff]

    counts = {}
    for a in remaining:
        # x and y have ratio a/c in lowest terms, so y/g is divisible by a.
        divisibles = list(candidates(high, low, full, radix, a, g))
        if len(divisibles) < cutoff:
            continue
        for c in range(a // b + 1, a):
            if gcd(c, a) != 1:
                continue
            hits = 0
            for q in divisibles:
                x = q * c
                if hi_mask[x // radix] ^ lo_mask[x % radix] == full:
                    hits += 1
            counts[a, c] = hits
    winners = sorted(r for r, count in counts.items() if count >= cutoff)
    assert winners and max(counts.values()) == cutoff

    # Count the original proposal separately, without a conjectured formula.
    # The proof in RatioBound.lean restricts its only possible pairs to these b indices.
    p = b - 1
    num = (b - 2) * b**b + 1
    den = b**b - b**2 + b - 1
    proposed = 0

    def valid(n):
        return n < b**b and hi_mask[n // radix] ^ lo_mask[n % radix] == full

    for k in range(1, b + 1):
        x, rx = divmod(k * den, p*p)
        y, ry = divmod(k * num, p*p)
        proposed += int(rx == ry == 0 and valid(x) and valid(y))
    print(f"Base {b:2}: maximum {cutoff:6} at {winners}, proposal {proposed}", flush=True)
    return [b, proposed, cutoff, " ".join(f"{a}/{c}" for a, c in winners),
            g, width, top, len(remaining), len(counts)]


INK, GRAY, LINE = "#152e42", "#4b6475", "#d4e0e6"
BLUE, GREEN, RUST = "#225ea8", "#00796e", "#b7471b"


class Figure:
    def __init__(self, title, caption):
        self.items = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="500" viewBox="0 0 1120 500" role="img">',
            f'<title>{title}</title><desc>{caption}</desc>',
            '<rect width="1120" height="500" rx="14" fill="#fafcfd"/>',
            '<g font-family="DejaVu Sans, Arial, sans-serif">',
        ]
        self.text(32, 45, title, 28, INK, 700)
        self.text(32, 78, caption, 17)
        self.line(32, 99, 1088, 99)

    def text(self, x, y, msg, size=16, color=GRAY, weight=400, anchor="start"):
        self.items.append(f'<text x="{x:.2f}" y="{y:.2f}" fill="{color}" font-size="{size}" '
                          f'font-weight="{weight}" text-anchor="{anchor}">{msg}</text>')

    def line(self, a, b, x, y, color=LINE, width=1):
        self.items.append(f'<path d="M{a:.2f} {b:.2f} L{x:.2f} {y:.2f}" stroke="{color}" stroke-width="{width}"/>')

    def save(self, name):
        self.items.append("</g></svg>")
        (OUT / name).write_text("\n".join(self.items) + "\n", encoding="utf-8")


def plot(rows):
    f = Figure("Which ratio gives the most pairs?",
               "Each base uses every digit once per word, including zero. The number of pairs is shown on a logarithmic scale.")
    def x(b):
        return 143 + 124 * (b-3)

    def y(n):
        return 410 - 47 * log10(n)

    for tick in [1, 10, 100, 1000, 10000, 100000]:
        f.line(104, y(tick), 1075, y(tick))
        f.text(90, y(tick)+5, f"{tick:,}", 15, GRAY, 400, "end")
    for b, proposal, highest, winner, *_ in rows:
        center = x(b)
        hi, lo = y(highest), y(proposal)
        f.line(center, hi, center, lo, "#a7bfd0", 3)
        f.items.append(f'<circle cx="{center}" cy="{hi:.2f}" r="6.5" fill="{GREEN}"/>')
        f.text(center, hi-14, f"{highest:,}", 17, GREEN, 700, "middle")
        if proposal != highest:
            f.items.append(f'<circle cx="{center}" cy="{lo:.2f}" r="5" fill="{RUST}"/>')
            f.text(center, lo+20, proposal, 15, RUST, 700, "middle")
        else:
            f.items.append(f'<circle cx="{center}" cy="{lo:.2f}" r="9" stroke="{RUST}" fill="none" stroke-width="2"/>')
        f.text(center, 444, str(b), 17, INK, 700, "middle")
        f.text(center, 476, winner.removesuffix("/1"), 17, GREEN, 700, "middle")
    f.text(32, 444, "Base", 16, INK, 700)
    f.text(32, 476, "Winner", 16, GREEN, 700)
    f.text(105, 132, "Maximum count", 17, GREEN, 700)
    f.text(295, 132, "Count at the proposed ratio", 17, RUST, 700)
    f.save("maxima.svg")


def carry_example():
    b = 14
    digits = [1, 5, 9, 10, 0, 11, 6, 2, 12, 7, 3, 13, 8, 4]
    carries, output = [0], []
    for v in digits:
        q, r = divmod(3*v + carries[-1], b)
        carries.append(q)
        output.append(r)
    assert carries[-1] == 0
    assert sorted(digits) == sorted(output) == list(range(b))
    f = Figure("A tripling example in base 14",
               "Start at the units digit on the left. Each column sends its carry to the next column on the right.")
    labels = ["Position", "Input digit", "Carry in", "Output digit", "Carry out"]
    table = [range(b), digits, carries[:-1], output, carries[1:]]
    for start, end, color in [(0, 4, "#e5edf5"), (5, 7, "#dcefe9"),
                              (8, 10, "#e5edf5"), (11, 13, "#dcefe9")]:
        f.items.append(f'<rect x="{179+64*start}" y="119" width="{64*(end-start+1)-6}" height="277" rx="8" fill="{color}"/>')
    for j, (label, row) in enumerate(zip(labels, table)):
        color = [GRAY, BLUE, GRAY, GREEN, GRAY][j]
        f.text(32, 159+53*j, label, 17, color, 700)
        for i, n in enumerate(row):
            f.text(208+64*i, 159+53*j, n, 22 if j in (1, 3) else 17,
                   color, 700 if j in (1, 3) else 400, "middle")
    f.text(32, 439, "At position 2, three times 9 plus the incoming carry 1 gives 28.", 18, INK, 700)
    f.text(32, 472, "Write 0 and carry 2. Both digit rows contain every integer from 0 through 13 exactly once.", 17)
    f.save("carries.svg")


if __name__ == "__main__":
    OUT.mkdir(exist_ok=True)
    rows = [solve(b) for b in TARGET]
    with (OUT / "maxima.csv").open("w", newline="") as fp:
        csv = writer(fp, lineterminator="\n")
        csv.writerow(["base", "proposed_pairs", "maximum_pairs", "maximizers",
                      "common_divisor", "suffix_width", "numerator_limit",
                      "after_residue_bounds", "ratios_counted_exactly"])
        csv.writerows(rows)
    plot(rows)
    carry_example()
