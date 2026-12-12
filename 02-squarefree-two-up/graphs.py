"""Plot the observed prime returns and check the Lean sieve checkpoints independently."""
import csv
from html import escape
from math import isqrt, log2, log
from pathlib import Path
import re
from experiment import main as generate_hits

ROOT = Path(__file__).parent
OUT = ROOT / "figures"
NAVY, TEXT, GREEN, RUST, GRID = "#162e44", "#415c72", "#00776c", "#b54b1e", "#d9e3eb"


class Chart:
    def __init__(self, height, title, caption):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img">',
            f"<title>{escape(title)}</title>",
            f"<desc>{escape(caption)}</desc>",
            f'<rect width="1120" height="{height}" fill="#f7fafb" rx="14"/>',
        ]
        self.text(42, 48, title, 30, NAVY, 700)
        self.text(42, 81, caption, 18)

    def text(self, x, y, value, size=17, fill=TEXT, weight=400, anchor="start"):
        font = "Arial,Helvetica,sans-serif"
        self.items.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="{font}" '
            f'font-size="{size}" fill="{fill}" font-weight="{weight}">{escape(str(value))}</text>'
        )

    def line(self, x, y, x2, y2, color=GRID, width=1):
        self.items.append(
            f'<line x1="{x}" x2="{x2}" y1="{y}" y2="{y2}" stroke="{color}" stroke-width="{width}"/>'
        )

    def dot(self, x, y, color, radius):
        self.items.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{color}"/>')

    def save(self, name):
        (OUT / f"{name}.svg").write_text("\n".join(self.items + ["</svg>", ""]), encoding="utf-8")


def plot_returns(hits):
    f = Chart(598, "When each prime returns",
              "A dot marks a term divisible by the prime on that row. One grid interval doubles the shifted index n + 1.")

    def x(n):
        return round(118 + 77 * (log2(n + 1) - 1), 2)

    f.dot(51, 123, NAVY, 6)
    f.text(65, 129, "First occurrence")
    f.dot(284, 123, RUST, 6)
    f.text(298, 129, "Later than the first possible return")
    f.dot(675, 123, GREEN, 6)
    f.text(689, 129, "First possible return")
    f.text(46, 171, "Prime", 15, NAVY, 700)
    for k in range(1, 14):
        xi = x(2**k - 1)
        f.line(xi, 188, xi, 550)
        f.text(xi, 171, f"{2**k:,}", 15, TEXT, 500, "middle")
    for row, p in enumerate([2, 3, 5, 7, 11, 13, 17, 19, 23, 29]):
        y = 201 + row * 37
        f.text(77, y + 6, p, 18, NAVY, 700, "end")
        f.line(x(1), y, x(10000), y, "#e5ecf1")
        prev = None
        for n in hits[p]:
            color = NAVY if prev is None else (GREEN if n == 2*prev + 1 else RUST)
            if prev is not None and color == GREEN:
                f.line(x(prev), y, x(n), y, "#79bcb1", 2)
            f.dot(x(n), y, color, 6)
            prev = n
    f.text(580, 579, "Shifted index n + 1     ·     10,000 terms computed", 17, TEXT, 500, "middle")
    f.save("returns")


def verify_sieve():
    source = (ROOT / "TwoUp.lean").read_text(encoding="utf-8")
    rows = [(int(v), int(y)) for v, y in re.findall(
        r"^theorem pi_\d+ : Nat.primeCounting (\d+) = (\d+) :=", source, re.MULTILINE)]
    assert len(rows) == 191 and rows == sorted(rows)
    limit = rows[-1][0]
    assert limit == 3_400_000
    is_prime = bytearray([1]) * (limit + 1)
    is_prime[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            is_prime[p*p::p] = bytes(1 + (limit - p*p)//p)
    last = total = 0
    for v, y in rows:
        total += sum(is_prime[last+1:v+1])
        assert total == y, (v, total, y)
        last = v
    with (OUT / "prime-counts.csv").open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["x", "prime_count"])
        writer.writerows(rows)
    print(f"Verified {len(rows)} checkpoints through π({limit:,}) = {total:,}.")
    return rows


def plot_sieve(rows):
    f = Chart(466, "The 191 prime counts behind the proof",
              "Each dot uses a count checked in Lean and Python. The ratio compares that count with x / log x.")

    def x(v):
        return round(111 + 942 * log(v/1000) / log(4000), 2)

    def y(ratio):
        return round(385 - (ratio - 1) * 1140, 2)

    for tick in (1, 1.05, 1.1, 1.15, 1.2):
        f.text(94, y(tick) + 5, f"{tick:.2f}", 16, TEXT, 500, "end")
        f.line(111, y(tick), 1053, y(tick), "#9eb2c1" if tick == 1 else GRID)
    for v in [1000, 10000, 100000, 1000000, 3400000]:
        f.line(x(v), 117, x(v), 385)
        f.text(x(v), 412, f"{v:,}", 15, TEXT, 500, "middle")
    f.text(42, 126, "π(x) log(x) / x", 16, NAVY, 700)
    for v, count in rows:
        ordinate = y(count * log(v) / v)
        assert 117 <= ordinate <= 385
        f.dot(x(v), ordinate, RUST if v == rows[-1][0] else GREEN, 4)
    f.text(572, 449, "Sieve endpoint x     ·     logarithmic scale", 17, TEXT, 500, "middle")
    f.save("prime-counts")


if __name__ == "__main__":
    _, hits = generate_hits()
    plot_returns(hits)
    plot_sieve(verify_sieve())
