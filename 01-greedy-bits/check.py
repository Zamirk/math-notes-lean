"""Reproduce the two plots with integer arithmetic and the Python standard library."""
from html import escape
from pathlib import Path
import csv

HERE = Path(__file__).parent / "figures"


def greedy(last_exponent):
    """Generate through the term following 2^last_exponent - 1.

    The visited masks together with zero are closed downwards under bit
    inclusion. For a fixed admissible binary prefix, the largest completion
    contains all the others as submasks. Its presence certifies exhaustion.
    """
    used = {0}
    a = [0]
    high = 1
    while True:
        prev = a[-1]
        bit = high
        y = 0
        while bit:
            if not (prev & bit) and (y | ((bit - 1) & ~prev)) in used:
                y |= bit
            bit >>= 1
        assert y > 0 and y not in used and y & prev == 0
        # The immediate submasks suffice for downward closure.
        remaining = y
        while remaining:
            b = remaining & -remaining
            assert y - b in used
            remaining -= b
        if y == high:
            high *= 2
        a.append(y)
        used.add(y)
        if prev == 2**last_exponent - 1:
            return a


def literal(count):
    """Run the definition directly, scanning all smaller integers."""
    a = [0]
    used = {0}
    for _ in range(count):
        y = 1
        while y in used or y & a[-1]:
            y += 1
        a.append(y)
        used.add(y)
    return a


def save(name, header, rows):
    with (HERE / (name + ".csv")).open("w", newline="") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def compute(N=16):
    seq = greedy(N)
    assert seq[:2049] == literal(2048)
    pos = {x: j for j, x in enumerate(seq)}
    assert len(pos) == len(seq)
    summary = []
    chains = []
    for n in range(1, N + 1):
        m = 1 << n
        i = pos[m - 1]
        p = seq[i + 1]
        assert p % m == 0
        summary.append((n, m - 1, i, p, p // m))
        last = None
        for r in range(n):
            x = m - (1 << r)
            j = pos[x]
            y = seq[j + 1]
            assert y % m < 1 << r
            if last:
                assert j + 1 < last[0] and y < last[1]
            last = (j, y)
            chains.append((n, r, x, f"{x:0{n}b}", j, y, y // m, y % m))
    save("successors", ("n", "mask", "index", "successor", "quotient"), summary)
    save("chains", ("n", "r", "mask", "binary", "index", "successor", "quotient", "remainder"), chains)
    print(f"Checked {len(seq)-1:,} terms, {len(chains)} masks, {len(summary)} chains.")
    return summary, chains


NAVY, MUTED, TEAL, ORANGE = "#152d44", "#4b6479", "#087569", "#bd471a"
GRID, BG = "#dce6ec", "#f7fafb"


class Figure:
    def __init__(self, height, title, caption):
        self.items = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="{height}" viewBox="0 0 1120 {height}" role="img">',
            f"<title>{escape(title)}</title>",
            f"<desc>{escape(caption)}</desc>",
            f'<rect width="1120" height="{height}" fill="{BG}" rx="16"/>',
        ]
        self.text(42, 49, title, 30, NAVY, 700)
        self.text(42, 82, caption, 18, MUTED)

    def text(self, x, y, value, size=17, fill=MUTED, weight=400, anchor="start", mono=False):
        font = "DejaVu Sans Mono,monospace" if mono else "Arial,Helvetica,sans-serif"
        self.items.append(
            f'<text x="{x}" y="{y}" text-anchor="{anchor}" font-family="{font}" '
            f'font-size="{size}" fill="{fill}" font-weight="{weight}">{escape(str(value))}</text>'
        )

    def line(self, x, y, x2, y2, color=GRID, width=1):
        self.items.append(
            f'<line x1="{x}" x2="{x2}" y1="{y}" y2="{y2}" stroke="{color}" stroke-width="{width}"/>'
        )

    def save(self, name):
        (HERE / f"{name}.svg").write_text("\n".join(self.items + ["</svg>", ""]), encoding="utf-8")


def plot_chain(masks):
    rows = [row for row in masks if row[0] == 10]
    f = Figure(580, "Clear one bit and the next value falls",
               "Each row shows a different position in A109812. The number after the mask is always smaller on the next row.")
    f.text(43, 133, "r", 16, NAVY, 700)
    f.text(90, 133, "Binary mask", 16, NAVY, 700)
    f.text(317, 133, "Position", 16, NAVY, 700, "end")
    f.text(366, 133, "Immediate successor", 16, NAVY, 700)
    f.text(1067, 133, "Value", 16, NAVY, 700, "end")
    f.line(42, 146, 1076, 146)
    for r, row in enumerate(rows):
        _, _, _, binary, j, y, _, _ = row
        cy = 171 + 39 * r
        color = ORANGE if r == 0 else TEAL
        f.text(43, cy + 6, r, 17)
        f.text(90, cy + 6, binary, 19, NAVY, 500, mono=True)
        f.text(317, cy + 6, f"{j:,}", 17, MUTED, 400, "end")
        f.line(366, cy, 971, cy, "#e5edf0", 17)
        f.line(366, cy, 366 + round(605 * y / rows[0][5], 2), cy, color, 17)
        f.text(1067, cy + 6, f"{y:,}", 18, color, 700, "end")
    f.save("chains")


def plot_successors(rows):
    f = Figure(490, "The first sixteen successor quotients",
               "Divide the term immediately after the all-ones mask by 2ⁿ. Every point is an exact integer.")
    for tick in range(0, 17, 4):
        y = 410 - tick * 16
        f.line(78, y, 1074, y)
        f.text(58, y + 6, tick, 16, MUTED, 400, "end")
    for n, _, _, _, quotient in rows:
        x = 112 + 62 * (n - 1)
        y = 410 - quotient * 16
        f.line(x, 410, x, y, "#9accc7", 5)
        f.items.append(f'<circle cx="{x}" cy="{y}" r="7" fill="{TEAL}"/>')
        f.text(x, y - 15, quotient, 17, NAVY, 700, "middle")
        f.text(x, 436, n, 16, MUTED, 400, "middle")
    f.text(576, 471, "Number of one-bits, n", 17, NAVY, 500, "middle")
    f.save("successors")


if __name__ == "__main__":
    HERE.mkdir(exist_ok=True)
    data, masks = compute()
    plot_chain(masks)
    plot_successors(data)
