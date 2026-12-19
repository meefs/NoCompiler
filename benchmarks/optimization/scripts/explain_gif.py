#!/usr/bin/env python3
"""Animated GIF of a rewrite: the original and the candidate side by side, one step per frame.

Two ways to use it:

  # from a spec (a hand-written walkthrough, as nocompiler-self/deceq.gif)
  explain_gif.py spec SPEC.json OUT.gif

  # straight from two assembly files: the unchanged lines dimmed, the removed and added lines
  # highlighted (long unchanged runs are folded; label operands are ignored when matching lines, and the
  # edit distance is the instruction-level Levenshtein distance)
  explain_gif.py diff ORIG.s CAND.s OUT.gif --title "..." [--subtitle "..."]

The spec is JSON:

  {"title": "...", "subtitle": "...",
   "left":  {"head": "original",  "sub": "104 instructions", "lines": ["0x00 | ldrb w8, [x20, #7] | a", ...]},
   "right": {"head": "candidate", "sub": "16 instructions",  "lines": [...]},
   "steps": [{"caption": "1  read the tags", "left": ["a"], "right": ["a"],
              "left_regs": "w8 = 5", "right_regs": "w8 = 5",
              "left_marks": {"a": "note"}, "ms": 1700}, ...]}

Each line is "ADDRESS | INSTRUCTION | GROUP"; a step highlights the lines of the groups it names, and
a mark is drawn at the right of the first line of its group (or of the line whose group ends in "*").
The group "dots" draws the line dimmed (for "… 16 handlers"). Fonts: DejaVu Sans / Sans Mono, found
with --font-dir, $NC_GIF_FONTS, matplotlib's copy, or the usual system font directories.
"""
import argparse
import difflib
import glob
import json
import os
import re
import sys

from PIL import Image, ImageDraw, ImageFont

W, H = 1280, 720
BG, PANEL = (22, 24, 30), (32, 35, 44)
FG, DIM, ADDR = (215, 218, 226), (120, 126, 140), (95, 102, 118)
ORANGE, GREEN, BLUE = (255, 159, 67), (80, 200, 140), (100, 170, 255)
HL = {ORANGE: (70, 50, 30), GREEN: (28, 62, 48)}
LX, RX, TOP, PW = 40, 660, 140, 580
MAX_ROWS = 24


def font_dir(arg):
    cands = [arg, os.environ.get("NC_GIF_FONTS")]
    try:
        import matplotlib
        cands.append(os.path.join(os.path.dirname(matplotlib.__file__), "mpl-data/fonts/ttf"))
    except ImportError:
        pass
    for root in cands:
        if root and os.path.exists(os.path.join(root, "DejaVuSansMono.ttf")):
            return root
    for pat in ("/usr/share/fonts/**/DejaVuSansMono.ttf", os.path.expanduser("~/.local/share/fonts/**/DejaVuSansMono.ttf"),
                "/Library/Fonts/DejaVuSansMono.ttf"):
        hit = glob.glob(pat, recursive=True)
        if hit:
            return os.path.dirname(hit[0])
    sys.exit("DejaVu fonts not found: pass --font-dir (a directory with DejaVuSans*.ttf, e.g. dejavu-fonts-ttf/ttf)")


class Fonts:
    def __init__(self, d):
        self.d = d
        f = lambda n, s: ImageFont.truetype(os.path.join(d, n), s)
        self.mono, self.monob = f("DejaVuSansMono.ttf", 15), f("DejaVuSansMono-Bold.ttf", 15)
        self.head, self.title = f("DejaVuSans-Bold.ttf", 19), f("DejaVuSans-Bold.ttf", 26)
        self.small = f("DejaVuSans.ttf", 14)

    def code(self, size):
        """The listing fonts at a size (smaller for long listings)."""
        f = lambda n: ImageFont.truetype(os.path.join(self.d, n), size)
        return f("DejaVuSansMono.ttf"), f("DejaVuSansMono-Bold.ttf")


def parse_lines(lines):
    rows = []
    for ln in lines:
        parts = [p.strip() for p in ln.split("|")]
        parts += [""] * (3 - len(parts))
        rows.append(tuple(parts[:3]))
    return rows


def draw_frame(spec, fn, step):
    left, right = parse_lines(spec["left"]["lines"]), parse_lines(spec["right"]["lines"])
    n = max(len(left), len(right))
    # a listing longer than the panel holds at full size: smaller lines, then two columns
    room = H - TOP - 20 - 44 - 40
    cols = 1 if n * 14 <= room else 2
    per = -(-n // cols)
    lh = min(21, room // per)
    mono, monob = (fn.mono, fn.monob) if lh >= 21 else fn.code(max(8, lh - 3))
    colw = PW // cols
    im = Image.new("RGB", (W, H), BG)
    d = ImageDraw.Draw(im)
    d.text((40, 28), spec["title"], font=fn.title, fill=FG)
    if spec.get("subtitle"):
        d.text((40, 66), spec["subtitle"], font=fn.small, fill=DIM)
    if step.get("caption"):
        d.text((40, 96), step["caption"], font=fn.head, fill=ORANGE)
    h = min(44 + lh * per + 40, H - TOP - 20)
    for x, side, rows, color in ((LX, "left", left, ORANGE), (RX, "right", right, GREEN)):
        meta, hl = spec[side], set(step.get(side, []))
        regs, marks = step.get(side + "_regs"), step.get(side + "_marks") or {}
        d.rounded_rectangle((x, TOP, x + PW, TOP + h), 10, fill=PANEL)
        d.text((x + 16, TOP + 10), meta.get("head", side), font=fn.head, fill=FG)
        sub = meta.get("sub", "")
        d.text((x + PW - 16 - d.textlength(sub, font=fn.small), TOP + 14), sub, font=fn.small, fill=DIM)
        anchors = {g.rstrip("*") for _, _, g in rows if g.endswith("*")}
        shown = set()
        code_x = 16 + int(d.textlength("0x000 ", font=mono))
        for k, (a, t, g) in enumerate(rows):
            cx, y = x + colw * (k // per), TOP + 44 + lh * (k % per)
            star, g = g.endswith("*"), g.rstrip("*")
            on = g in hl
            if on:
                d.rectangle((cx + 6, y - 1, cx + colw - 6, y + lh - 2), fill=HL[color])
            if g == "dots":
                d.text((cx + code_x, y), t, font=mono, fill=DIM)
            else:
                d.text((cx + 16, y), a, font=mono, fill=ADDR)
                d.text((cx + code_x, y), t, font=monob if on else mono,
                       fill=color if on else DIM if g == "same" else FG)
            if g in marks and g not in shown and (star or g not in anchors):
                shown.add(g)
                d.text((cx + colw - 16 - d.textlength(marks[g], font=fn.small), y + 2), marks[g], font=fn.small,
                       fill=color)
        if regs:
            d.text((x + 16, TOP + h - 30), regs, font=fn.monob, fill=BLUE)
    return im


def render(spec, out, fn):
    frames = [draw_frame(spec, fn, s) for s in spec["steps"]]
    durs = [s.get("ms", 1800) for s in spec["steps"]]
    pal = [f.convert("P", palette=Image.ADAPTIVE, colors=64) for f in frames]
    pal[0].save(out, save_all=True, append_images=pal[1:], duration=durs, loop=0, optimize=True)
    print(f"{out}: {len(frames)} frames, {os.path.getsize(out) // 1024} KB")


INSN = re.compile(r"^\s*(?:[0-9a-f]+:\s+(?:[0-9a-f]{2}\s?){4}\s+)?([a-z][a-z0-9.]*\b.*)$", re.I)


def read_asm(path):
    """Instructions of an assembly file or objdump listing (labels, directives and comments dropped)."""
    out = []
    for raw in open(path):
        s = re.split(r"//|;|\s@\s", raw)[0].rstrip()
        s = re.sub(r"^\s*[\w.$]+:\s*", "", s)
        if not s.strip() or s.strip().startswith("."):
            continue
        m = INSN.match(s)
        if m:
            mn, _, rest = re.sub(r"\s+", " ", m.group(1).strip()).partition(" ")
            out.append(f"{mn.ljust(4)} {rest}" if rest else mn)
    return out


def key(insn):
    """An instruction with its label operands replaced (labels differ between a listing and a rewrite)."""
    return re.sub(r"\.?L[\w$.]+|\b0x[0-9a-f]+\b(?=\s*$)|<[^>]*>", "<L>", insn)


def levenshtein(a, b):
    prev = list(range(len(b) + 1))
    for i, x in enumerate(a, 1):
        cur = [i]
        for j, y in enumerate(b, 1):
            cur.append(min(prev[j] + 1, cur[j - 1] + 1, prev[j - 1] + (x != y)))
        prev = cur
    return prev[-1]


def fold(rows, keep):
    """Fold runs of unchanged rows longer than 2*keep+1 into one dimmed line."""
    out, i = [], 0
    while i < len(rows):
        if rows[i][2] != "same":
            out.append(rows[i]); i += 1; continue
        j = i
        while j < len(rows) and rows[j][2] == "same":
            j += 1
        run = rows[i:j]
        if len(run) > 2 * keep + 1:
            out += run[:keep] + [("", f"…  {len(run) - 2 * keep} unchanged", "dots")] + run[-keep:]
        else:
            out += run
        i = j
    return out


def diff_spec(orig, cand, title, subtitle):
    a, b = read_asm(orig), read_asm(cand)
    ka, kb = [key(x) for x in a], [key(x) for x in b]
    sm = difflib.SequenceMatcher(None, ka, kb, autojunk=False)
    L, R = [], []
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        L += [(f"{4 * k:#x}", a[k], "same" if tag == "equal" else "del") for k in range(i1, i2)]
        R += [(f"{4 * k:#x}", b[k], "same" if tag == "equal" else "add") for k in range(j1, j2)]
    keep = 1
    while True:
        Lf, Rf = fold(L, keep), fold(R, keep)
        if max(len(Lf), len(Rf)) <= MAX_ROWS or keep == 0:
            break
        keep -= 1
    edits = levenshtein(ka, kb)
    line = lambda r: " | ".join(r)
    return {
        "title": title, "subtitle": subtitle,
        "left": {"head": "original", "sub": f"{len(a)} instructions", "lines": [line(r) for r in Lf]},
        "right": {"head": "candidate", "sub": f"{len(b)} instructions", "lines": [line(r) for r in Rf]},
        "steps": [
            {"caption": "", "ms": 2000},
            {"caption": f"removed ({sum(1 for r in L if r[2] == 'del')})", "left": ["del"], "ms": 2200},
            {"caption": f"added ({sum(1 for r in R if r[2] == 'add')})", "right": ["add"], "ms": 2200},
            {"caption": f"{len(a)} → {len(b)} instructions · edit distance {edits}", "left": ["del"],
             "right": ["add"], "ms": 3200},
        ],
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--font-dir")
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("spec"); s.add_argument("spec"); s.add_argument("out")
    s = sub.add_parser("diff"); s.add_argument("orig"); s.add_argument("cand"); s.add_argument("out")
    s.add_argument("--title", required=True); s.add_argument("--subtitle", default="")
    s.add_argument("--dump-spec", help="also write the generated spec (to edit by hand)")
    args = ap.parse_args()
    fn = Fonts(font_dir(args.font_dir))
    if args.cmd == "spec":
        render(json.load(open(args.spec)), args.out, fn)
    else:
        spec = diff_spec(args.orig, args.cand, args.title, args.subtitle)
        if args.dump_spec:
            json.dump(spec, open(args.dump_spec, "w"), indent=1, ensure_ascii=False)
        render(spec, args.out, fn)


if __name__ == "__main__":
    main()
