"""Finish the 3D frames into the film: lens effects, bloom, grain, captions, end card.

    python compose.py OUT_DIR [--still SECONDS,...] [--crf 20]

Reads OUT_DIR/frames/NNNN.png (scene.py) and OUT_DIR/soundtrack.wav (audio.py)
and writes OUT_DIR/nocompiler-demo.mp4 with the ffmpeg bundled by
imageio-ffmpeg (or `ffmpeg` on PATH). The end card: the word NoCompiler
opens into Not Only Compilers.
"""

import os
import shutil
import subprocess
import sys

import numpy as np
from PIL import Image, ImageDraw, ImageFilter, ImageFont

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import json  # noqa: E402

from timeline import CAPTIONS, DISSOLVES, FPS, H, NFRAMES, POSTER, SHOTS, TAGS, TOTAL, W  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else os.path.join(HERE, "..", "out"))
FONTS = os.path.join(OUT, "fonts")
MP4 = os.path.join(OUT, "nocompiler-demo.mp4")


def opt(name, default=None):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def font(name, size):
    return ImageFont.truetype(os.path.join(FONTS, name + ".ttf"), size)


CAP = font("Archivo-Medium", 46)
TITLE = font("Archivo-ExtraBoldExp", 128)
SUB = font("Archivo-Medium", 40)
MONO = font("IBMPlexMono-Medium", 36)
SMALL = font("Archivo-Medium", 30)
INK = (241, 237, 228)
DIM = (165, 161, 152)
RED = (224, 36, 27)


def smooth(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3 - 2 * x)


def ramp(t, a, b):
    return smooth((t - a) / (b - a))


END0 = SHOTS[-1][1]
yy, xx = np.mgrid[0:H, 0:W]
VIGNETTE = 1 - 0.38 * np.clip((((xx - W / 2) / (W * 0.62)) ** 2 + ((yy - H / 2) / (H * 0.72)) ** 2), 0, 1) ** 1.4
VIGNETTE = VIGNETTE[..., None].astype(np.float32)
CA = 0.0010
HALATION = (0.20, 0.07, 0.02)


def aberrate(img):
    r, g, b = img.split()

    def scale(ch, k):
        w, h = round(W * (1 + k)), round(H * (1 + k))
        big = ch.resize((w, h), Image.BICUBIC)
        x, y = (w - W) // 2, (h - H) // 2
        if k >= 0:
            return big.crop((x, y, x + W, y + H))
        out = Image.new("L", (W, H))
        out.paste(ch)
        out.paste(big, (-x, -y))
        return out
    return Image.merge("RGB", (scale(r, CA), g, scale(b, -CA)))


def grade(img, f):
    img = aberrate(img)
    a = np.asarray(img, dtype=np.float32) / 255.0
    # only real highlights bloom: from 0.55, a large lit sheet of paper fogged its own text
    bright = np.clip(a - 0.72, 0, 1) * 2.4
    small = Image.fromarray((bright * 255).astype(np.uint8)).resize((W // 4, H // 4), Image.BILINEAR)
    acc = np.zeros_like(a)
    for r, w in ((3, 0.5), (10, 0.4), (26, 0.32)):
        b = small.filter(ImageFilter.GaussianBlur(r)).resize((W, H), Image.BILINEAR)
        acc += np.asarray(b, dtype=np.float32) / 255.0 * w
    hot = np.clip(a.max(axis=2, keepdims=True) - 0.78, 0, 1) * 4.0
    hs = Image.fromarray((np.clip(hot[..., 0], 0, 1) * 255).astype(np.uint8)).resize((W // 2, H // 2), Image.BILINEAR)
    hal = np.asarray(hs.filter(ImageFilter.GaussianBlur(4)).resize((W, H), Image.BILINEAR), dtype=np.float32) / 255.0
    acc += hal[..., None] * np.array(HALATION, dtype=np.float32)
    out = 1 - (1 - a) * (1 - np.clip(acc, 0, 1))
    # a gentle split tone: cool shadows, warm highlights
    lum = out.mean(axis=2, keepdims=True)
    out += (np.array([-0.010, 0.0, 0.016]) * (1 - lum) + np.array([0.012, 0.004, -0.010]) * lum).astype(np.float32)
    out *= VIGNETTE
    rng = np.random.default_rng(f)
    out += rng.normal(0, 0.006, (H // 2, W // 2, 1)).repeat(2, 0).repeat(2, 1).astype(np.float32)
    return Image.fromarray((np.clip(out, 0, 1) * 255).astype(np.uint8))


def caption(img, t):
    for a, b, text in CAPTIONS:
        if a - 0.01 <= t <= b:
            k = ramp(t, a, a + 0.35) * (1 - ramp(t, b - 0.35, b))
            if k <= 0:
                continue
            layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
            d = ImageDraw.Draw(layer)
            f = CAP
            while d.textlength(text, font=f) > W - 260 and f.size > 32:
                f = font("Archivo-Medium", f.size - 2)
            tw = d.textlength(text, font=f)
            x, y = (W - tw) / 2, H - 150 + (1 - k) * 10
            pad = 28
            d.rounded_rectangle([x - pad, y - 18, x + tw + pad, y + 68], radius=10, fill=(7, 7, 7, int(170 * k)))
            d.rectangle([x - pad, y - 18, x - pad + 5, y + 68], fill=(*RED, int(255 * k)))
            d.text((x, y + (CAP.size - f.size) * 0.6), text, font=f, fill=(*INK, int(255 * k)))
            img = Image.alpha_composite(img.convert("RGBA"), layer).convert("RGB")
    return img


TAG_BLUE = (169, 220, 255)
TAG_TITLE = font("Archivo-Bold", 40)
TAG_SINCE = font("IBMPlexMono-Medium", 28)


def tag_image(title, since):
    """The name tag: a dark pill with a pale blue rim, the name and (if any) the year."""
    tmp = ImageDraw.Draw(Image.new("RGBA", (1, 1)))
    tw = tmp.textlength(title, font=TAG_TITLE)
    sw = tmp.textlength(since, font=TAG_SINCE)
    w, h = int(tw + sw + 24 * 2 + (18 if since else 0)), 66
    im = Image.new("RGBA", (w, h + 26), (0, 0, 0, 0))
    d = ImageDraw.Draw(im)
    d.rounded_rectangle([0, 0, w - 1, h - 1], radius=14, fill=(10, 22, 34, 205), outline=(*TAG_BLUE, 255), width=2)
    d.text((24, 10), title, font=TAG_TITLE, fill=(*INK, 255))
    d.text((24 + tw + 18, 21), since, font=TAG_SINCE, fill=(*TAG_BLUE, 255))
    # a small pointer under the pill
    d.polygon([(w / 2 - 9, h - 2), (w / 2 + 9, h - 2), (w / 2, h + 12)], fill=(*TAG_BLUE, 255))
    return im


TAG_IMAGES = {who: tag_image(title, since) for who, a, b, title, since in TAGS}


def tags(img, f):
    p = os.path.join(OUT, "anchors", f"{f:04d}.json")
    if not os.path.exists(p):
        return img
    with open(p) as fh:
        data = json.load(fh)
    ts = data["ts"]
    base = img.convert("RGBA")
    for who, a, b, title, since in TAGS:
        if who not in data["tags"]:
            continue
        x, y, z = data["tags"][who]
        k_in = ramp(ts, a, a + 0.35)
        k = k_in * (1 - ramp(ts, b, b + 0.35))
        if k <= 0.01 or z <= 0 or not (-40 < x < W + 40 and 0 < y < H + 200):
            continue
        pop = 0.55 + 0.45 * k_in + 0.12 * np.sin(np.pi * min(1.0, k_in))
        im = TAG_IMAGES[who]
        sw, sh = max(1, int(im.width * pop)), max(1, int(im.height * pop))
        im = im.resize((sw, sh), Image.LANCZOS)
        a_ = np.asarray(im).copy()
        a_[..., 3] = (a_[..., 3] * k).astype(np.uint8)
        im = Image.fromarray(a_)
        px = int(min(max(x - sw / 2, 24), W - sw - 24))
        py = int(min(max(y - sh - 6, 24), H - sh - 24))
        base.alpha_composite(im, (px, py))
    return base.convert("RGB")


def endcard(img, t):
    k = ramp(t, END0 + 0.2, END0 + 1.2)
    if k <= 0:
        return img
    blur = img.filter(ImageFilter.GaussianBlur(14 * k))
    blur = Image.blend(img, blur, k)
    a = np.asarray(blur, dtype=np.float32) * (1 - 0.8 * k)
    base = Image.fromarray(a.astype(np.uint8)).convert("RGBA")
    layer = Image.new("RGBA", (W, H), (0, 0, 0, 0))
    d = ImageDraw.Draw(layer)
    # NoCompiler -> No[t Only ]Compiler[s]
    ka = ramp(t, END0 + 0.7, END0 + 1.3)
    ko = ramp(t, END0 + 1.8, END0 + 2.9)
    parts = [("No", 1.0), ("t Only ", ko), ("Compiler", 1.0), ("s", ko)]
    widths = [d.textlength(p, font=TITLE) for p, _ in parts]
    total = sum(w * v for w, (_, v) in zip(widths, parts))
    x = (W - total) / 2
    y = 360 + (1 - ka) * 16
    for (p, v), w in zip(parts, widths):
        if v > 0.001 and ka > 0:
            alpha = int(255 * ka * (v ** 2 if v < 1 else 1))
            col = RED if p == "No" else INK
            # an inserted piece grows from its left edge: clip it to its current width
            if v < 1:
                piece = Image.new("RGBA", (int(w) + 4, TITLE.size + 60), (0, 0, 0, 0))
                ImageDraw.Draw(piece).text((0, 0), p, font=TITLE, fill=(*col, alpha))
                piece = piece.crop((0, 0, max(1, int(w * v)), piece.height))
                layer.alpha_composite(piece, (int(x), int(y)))
            else:
                d.text((x, y), p, font=TITLE, fill=(*col, alpha))
        x += w * v
    # a hairline, the tagline and the address
    kl = ramp(t, END0 + 2.6, END0 + 3.2)
    if kl > 0:
        lw = 520 * kl
        d.rectangle([(W - lw) / 2, 545, (W + lw) / 2, 547], fill=(*RED, int(255 * kl)))
        for i, tag in enumerate(("Let AI Directly Edit", "and Optimize Binaries.")):
            tw = d.textlength(tag, font=SUB)
            d.text(((W - tw) / 2, 576 + 54 * i + (1 - kl) * 10), tag, font=SUB, fill=(*DIM, int(255 * kl)))
    ku = ramp(t, END0 + 3.0, END0 + 3.6)
    if ku > 0:
        url = "nocompiler.dev"
        tw = d.textlength(url, font=MONO)
        x0, y0 = (W - tw) / 2, 730
        d.rounded_rectangle([x0 - 34, y0 - 18, x0 + tw + 34, y0 + 60], radius=12,
                            fill=(14, 14, 13, int(235 * ku)), outline=(*RED, int(255 * ku)), width=2)
        d.text((x0, y0), url, font=MONO, fill=(*INK, int(255 * ku)))
        gh = "github.com/nocompiler-dev/NoCompiler"
        tw = d.textlength(gh, font=SMALL)
        d.text(((W - tw) / 2, 840), gh, font=SMALL, fill=(128, 124, 116, int(255 * ku)))
    return Image.alpha_composite(base, layer).convert("RGB")


def raw(f):
    img = Image.open(os.path.join(OUT, "frames", f"{f:04d}.png")).convert("RGB")
    if img.size != (W, H):
        img = img.resize((W, H), Image.LANCZOS)
    return img


def frame(f):
    t = (f - 1) / FPS
    img = raw(f)
    for cut, d in DISSOLVES:
        if cut <= t < cut + d:
            k = (t - cut) / d
            k = k * k * (3 - 2 * k)
            img = Image.blend(raw(int(cut * FPS - 1e-9) + 1), img, k)  # the last frame before the cut
    img = grade(img, f)
    fade = ramp(t, 0.0, 0.9) * (1 - ramp(t, TOTAL - 0.8, TOTAL))
    img = tags(img, f)
    img = caption(img, t)
    img = endcard(img, t)
    if fade < 1:
        img = Image.fromarray((np.asarray(img, dtype=np.float32) * fade).astype(np.uint8))
    return img


def ffmpeg():
    try:
        import imageio_ffmpeg
        return imageio_ffmpeg.get_ffmpeg_exe()
    except ImportError:
        return shutil.which("ffmpeg")


def embed_cover(mp4, png):
    jpg = os.path.join(OUT, "cover.jpg")
    Image.open(png).convert("RGB").save(jpg, quality=90)
    tmp = mp4 + ".tmp.mp4"
    subprocess.run([ffmpeg(), "-y", "-loglevel", "error", "-i", mp4, "-i", jpg,
                    "-map", "0", "-map", "1", "-c", "copy", "-c:v:1", "mjpeg",
                    "-disposition:v:1", "attached_pic", "-movflags", "+faststart", tmp], check=True)
    os.replace(tmp, mp4)


def main():
    if opt("--still"):
        os.makedirs(os.path.join(OUT, "stills"), exist_ok=True)
        for s in opt("--still").split(","):
            s = float(s)
            p = os.path.join(OUT, "stills", f"final-{s:05.2f}.png")
            frame(int(round(s * FPS)) + 1).save(p)
            print("wrote", p)
        return
    crf = opt("--crf", "20")
    wav = os.path.join(OUT, "soundtrack.wav")
    audio_in = ["-i", wav] if os.path.exists(wav) else []
    audio_out = ["-c:a", "aac", "-b:a", "192k", "-shortest"] if audio_in else []
    p = subprocess.Popen([ffmpeg(), "-y", "-loglevel", "error", "-f", "rawvideo", "-pix_fmt", "rgb24",
                          "-s", f"{W}x{H}", "-r", str(FPS), "-i", "-", *audio_in, *audio_out,
                          "-c:v", "libx264", "-preset", "slow", "-crf", crf, "-pix_fmt", "yuv420p",
                          "-movflags", "+faststart", MP4], stdin=subprocess.PIPE)
    for f in range(1, NFRAMES + 1):
        p.stdin.write(frame(f).tobytes())
        if f % 48 == 0:
            print(f"{f}/{NFRAMES}", flush=True)
    p.stdin.close()
    p.wait()
    poster = os.path.join(OUT, "poster.png")
    frame(int(round(POSTER * FPS)) + 1).save(poster)
    embed_cover(MP4, poster)
    print("wrote", MP4)


if __name__ == "__main__":
    main()
