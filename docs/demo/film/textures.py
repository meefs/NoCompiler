"""Draw the film's 2D textures with Pillow.

    python textures.py OUT_DIR

Writes OUT_DIR/tex/:
  block_<key>.png   the face of each machine-code block (text on alpha)
  blocks.json       each face's size in metres and where its lines sit
  sheet_<key>.png   source-code sheets (paper)
  theorem.png       the engraving's height map (white = cut)
  screen/NNNN.png   the bench screen, one image per frame
Content comes from content.py; timing from timeline.py.
"""

import json
import math
import os
import re
import sys

import numpy as np
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw, ImageFilter, ImageFont

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import content  # noqa: E402
from timeline import BEAT, FPS, NFRAMES, to_story  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "..", "out"))
FONTS = os.path.join(OUT, "fonts")
TEX = os.path.join(OUT, "tex")
SYMBOLS = os.environ.get("NOC_FILM_SYMBOLS", "/usr/share/fonts/dejavu-sans-mono-fonts/DejaVuSansMono.ttf")

INK = (241, 237, 228)       # --ink
TEXT = (211, 207, 198)      # --text
DIM = (128, 124, 116)       # --faint
RED = (255, 59, 48)         # --red-bright
SPOT = (255, 98, 88)        # --spot
GREEN = (98, 201, 140)      # --green
YELLOW = (214, 169, 78)     # --yellow


class Mono:
    """IBM Plex Mono with DejaVu Sans Mono for the glyphs Plex lacks (∀, ∃, ∧, ¬, ≡ …)."""

    def __init__(self, weight, size):
        path = os.path.join(FONTS, f"IBMPlexMono-{weight}.ttf")
        self.f = ImageFont.truetype(path, size)
        self.fb = ImageFont.truetype(SYMBOLS, size)
        self.cmap = TTFont(path).getBestCmap()
        self.size = size
        self.adv = self.f.getlength("M")

    def draw(self, d, xy, text, fill):
        x, y = xy
        for ch in text:
            f = self.f if ord(ch) in self.cmap else self.fb
            d.text((x, y), ch, font=f, fill=fill)
            x += self.adv
        return x

    def width(self, text):
        return self.adv * len(text)


def sans(weight, size):
    return ImageFont.truetype(os.path.join(FONTS, f"Archivo-{weight}.ttf"), size)


# ---------------------------------------------------------------- blocks

PX_PER_M = 2000.0
PITCH = 46
MIN_H = 0.20  # metres


def block_face(key, title, lines):
    f = Mono("Medium", 32)
    ft = Mono("SemiBold", 30)
    pad_x, top, bottom = 56, 104, 44
    w = int(max(820, max(f.width(l) for l in lines) + 2 * pad_x))
    h_text = top + PITCH * len(lines) + bottom
    h = int(max(h_text, MIN_H * PX_PER_M))
    off = (h - h_text) // 2
    img = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    # title bar: the function's name, a hairline under it
    ft.draw(d, (pad_x, off + 34), title, (*INK, 255))
    d.rectangle([pad_x, off + top - 22, w - pad_x, off + top - 20], fill=(*DIM, 160))
    centers = []
    for i, l in enumerate(lines):
        y = off + top + i * PITCH
        body, _, comment = l.partition("#")
        x = f.draw(d, (pad_x, y), body, (*TEXT, 255) if not l.strip().endswith(":") else (*YELLOW, 255))
        if comment:
            f.draw(d, (x, y), "#" + comment, (*DIM, 255))
        centers.append(1.0 - (y + PITCH * 0.42) / h)
    img.save(os.path.join(TEX, f"block_{key}.png"))
    return {"w": w / PX_PER_M, "h": h / PX_PER_M, "lines": centers, "pitch": PITCH / h, "n": len(lines),
            "line_w": [(pad_x / w, min(1.0, (pad_x + f.width(l.rstrip()) + 12) / w)) for l in lines]}


# ---------------------------------------------------------------- sheets

KEYWORDS = set("""if else return for while const static inline unsafe extern fn let mut pub
use struct enum impl match break continue sizeof unsigned signed void int long char
bool u8 u16 u32 u64 usize i8 i16 i32 i64 isize""".split())
SYNTAX = {"kw": (22, 58, 150), "type": (0, 108, 112), "num": (168, 40, 30),
          "com": (112, 112, 100), "pre": (130, 50, 130), "text": (24, 24, 28)}


def tokens(line):
    """Split a line of C or Rust into (text, kind) runs, for an editor-like palette."""
    out, i = [], 0
    st = line.lstrip()
    if st.startswith("#") and not st.startswith("#["):
        return [(line, "pre")]
    for m in re.finditer(r"//.*$|[A-Za-z_][A-Za-z_0-9]*|0x[0-9a-fA-F]+|\d+|.", line):
        t = m.group(0)
        if t.startswith("//"):
            k = "com"
        elif t in KEYWORDS:
            k = "kw"
        elif re.fullmatch(r"[a-z0-9_]+_t|[A-Z][A-Za-z0-9]*", t):
            k = "type"
        elif re.fullmatch(r"0x[0-9a-fA-F]+|\d+", t):
            k = "num"
        else:
            k = "text"
        if out and out[-1][1] == k:
            out[-1] = (out[-1][0] + t, k)
        else:
            out.append((t, k))
    return out


def sheet(key, title, lines, rng):
    w, h = 1240, 1754
    # a slightly toned paper: pure white blows out under the workshop lamps
    base = np.full((h, w, 3), (206, 200, 186), np.float32)
    base += rng.normal(0, 3.0, (h, w, 1))                          # paper grain
    yy, xx = np.mgrid[0:h, 0:w]
    base *= (1 - 0.06 * (((xx - w / 2) / w) ** 2 + ((yy - h / 2) / h) ** 2))[..., None]
    img = Image.fromarray(np.clip(base, 0, 255).astype(np.uint8))
    d = ImageDraw.Draw(img)
    # big, heavy type so the code reads from across the bench; the Rust sheet,
    # seen close up, keeps its whole signature on one line
    size, step, n = (42, 62, 12) if key == "rust" else (62, 96, 15)
    f = Mono("SemiBold", size)
    ft = sans("Bold", 44)
    d.text((80, 80), title, font=ft, fill=(20, 20, 18))
    if key == "rust":
        d.text((80, 138), "safe Rust  ·  rust-lang/rust#160525", font=sans("Medium", 30), fill=(190, 34, 28))
    d.rectangle([80, 192, w - 80, 196], fill=(20, 20, 18))
    cols = int((w - 80 - 40) / f.adv)
    y = 236
    for l in lines[:n]:
        x = 80
        for text, kind in tokens(l[:cols]):
            x = f.draw(d, (x, y), text, SYNTAX[kind])
        y += step
    img = img.filter(ImageFilter.GaussianBlur(0.5))
    img.save(os.path.join(TEX, f"sheet_{key}.png"))


# ---------------------------------------------------------------- the engraving

def theorem():
    lines = content.theorem()
    f = Mono("SemiBold", 44)
    w = int(max(f.width(l) for l in lines) + 160)
    h = 140 + 70 * len(lines) + 100
    img = Image.new("L", (w, h), 0)
    d = ImageDraw.Draw(img)
    hdr = sans("Bold", 46)
    d.text((80, 40), "lean/NoCompiler/ISA/RV64/Typed/Checker/Soundness.lean", font=hdr, fill=150)
    for i, l in enumerate(lines):
        f.draw(d, (80, 140 + i * 70), l, 255)
    img.save(os.path.join(TEX, "theorem.png"))
    return {"w_px": w, "h_px": h}


# ---------------------------------------------------------------- the bench screen

SW, SH = 1280, 800


def smooth(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3 - 2 * x)


def typed(text_lines, t, t0, cps=70.0):
    """The lines as typed from t0 at cps characters per second."""
    n = int(max(0.0, t - t0) * cps)
    out = []
    for l in text_lines:
        if n <= 0:
            break
        out.append(l[:n])
        n -= len(l)
    return out, n > 0


class Screen:
    def __init__(self):
        self.f = Mono("Regular", 27)
        self.fb = Mono("SemiBold", 27)
        self.big = sans("Bold", 64)
        self.small = sans("Medium", 26)
        self.lh = 40

    def frame(self, t):
        img = Image.new("RGB", (SW, SH), (7, 7, 7))
        b = BEAT
        if t < b["checker_up"] + 0.2:
            return img  # off: the bench is empty
        d = ImageDraw.Draw(img)
        k_on = smooth((t - b["checker_up"] - 0.2) / 0.5)
        # header bar
        d.rectangle([0, 0, SW, 64], fill=(14, 14, 13))
        d.rectangle([0, 64, SW, 66], fill=(224, 36, 27))
        d.text((32, 15), "NoCompiler", font=sans("Bold", 32), fill=INK)
        d.text((260, 20), "inspection bench", font=self.small, fill=DIM)
        verdict = None
        x0, y = 40, 100
        if t < b["pair_in"] - 0.6:
            # the bench has just woken: a prompt, waiting for a pair to check
            cur = "_" if int(t * 2.5) % 2 == 0 else " "
            self.f.draw(d, (x0, y), "$ " + cur, TEXT)
        elif t < 44.0:
            lines, done = typed(content.EQUIV_CMD, t, b["pair_in"] + 0.6)
            for l in lines:
                self.f.draw(d, (x0, y), l, TEXT if l.startswith("$") else DIM)
                y += self.lh
            y += 14
            if done and b["pair_scan"] <= t < b["accept"]:
                spin = "⠋⠙⠹⠸⠼⠴⠦⠧⠇⠏"[int(t * 12) % 10]
                self.f.draw(d, (x0, y), f"{spin} exploring paths of both sides", DIM)
            if t >= b["accept"]:
                kk = smooth((t - b["accept"]) / 0.25)
                for c, l in content.EQUIV_OUT:
                    base = GREEN if c == "green" else DIM
                    col = tuple(int(v * kk + 7 * (1 - kk)) for v in base)
                    (self.fb if c == "green" else self.f).draw(d, (x0, y), l, col)
                    y += self.lh
                verdict = "EQUIVALENT"
        else:
            # shot 7: the stream of everyday blocks, each checked
            names = [v[0] for k, v in sorted(content.blocks().items()) if k.startswith("g")]
            n = int((t - 44.0) / b["period2"]) + 1
            for i in range(max(0, n - 12), n):
                self.f.draw(d, (x0, y), f"{names[i % len(names)]}: checked", TEXT)
                y += self.lh
            verdict = "CHECKED"
        if verdict:
            col = GREEN
            k = smooth((t - (b["accept"] if verdict == "EQUIVALENT" else 44.0)) / 0.3)
            if k > 0:
                tw = d.textlength(verdict, font=self.big)
                bx, by = SW - tw - 90, SH - 140
                d.rounded_rectangle([bx - 30, by - 14, SW - 60, by + 86], radius=10, outline=col, width=4)
                d.text((bx, by), verdict, font=self.big, fill=col)
        if k_on < 1:
            img = Image.blend(Image.new("RGB", (SW, SH), (7, 7, 7)), img, k_on)
        # scanlines
        a = np.asarray(img, np.float32)
        a[::3] *= 0.9
        return Image.fromarray(a.astype(np.uint8))


def main():
    os.makedirs(os.path.join(TEX, "screen"), exist_ok=True)
    meta = {}
    for key, (title, lines) in content.blocks().items():
        meta[key] = block_face(key, title, lines)
    rng = np.random.default_rng(5)
    for key, (title, lines) in content.sheets().items():
        sheet(key, title, lines, rng)
    meta["_theorem"] = theorem()
    with open(os.path.join(TEX, "blocks.json"), "w") as fh:
        json.dump(meta, fh, indent=1)
    only = sys.argv[sys.argv.index("--frames") + 1] if "--frames" in sys.argv else None
    s = Screen()
    rng_frames = range(1, NFRAMES + 1)
    if only:
        rng_frames = [int(x) for x in only.split(",")]
    last = None
    for f in rng_frames:
        t = to_story((f - 1) / FPS)
        p = os.path.join(TEX, "screen", f"{f:04d}.png")
        img = s.frame(t)
        img.save(p)
    print("textures in", TEX)


if __name__ == "__main__":
    main()
