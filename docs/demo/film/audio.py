"""Synthesize the film's soundtrack: a score and the workshop's sounds, under
the narration that voice.py reads.

    python audio.py OUT_DIR

Cues come from timeline.py and story.py (hammer strikes, sheets, pushes,
gate passes), so every sound lands on its frame. Writes OUT_DIR/soundtrack.wav
(48 kHz stereo). Everything is generated here, so there is nothing to license.
"""

import json
import os
import sys
import wave

import numpy as np
from scipy import signal

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import story  # noqa: E402
from timeline import BEAT, SEGMENTS, TOTAL, shot, to_film  # noqa: E402

END = shot("endcard")[1]  # story time

OUT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "out"))
SR = 48000
N = int(TOTAL * SR)
t = np.arange(N) / SR
rng = np.random.default_rng(17)
L = np.zeros(N)
R = np.zeros(N)


def env(points):
    ts, vs = zip(*points)
    return np.interp(t, ts, vs)


def add(x, at, gain=1.0, pan=0.0):
    """Mix x in at story time `at` (placed at the matching film time; nothing
    if the film does not show that moment)."""
    f = to_film(at)
    if f is None:
        return
    addf(x, f, gain, pan)


def addf(x, f, gain=1.0, pan=0.0):
    """Mix x in at film time f."""
    i = int(f * SR)
    if i >= N or i + len(x) <= 0:
        return
    if i < 0:
        x, i = x[-i:], 0
    x = x[: N - i] * gain
    L[i:i + len(x)] += x * np.sqrt(0.5 * (1 - pan))
    R[i:i + len(x)] += x * np.sqrt(0.5 * (1 + pan))


def bandpass(x, lo, hi, order=2):
    return signal.sosfilt(signal.butter(order, [lo, min(hi, SR / 2 - 100)], btype="band", fs=SR, output="sos"), x)


def lowpass(x, f, order=2):
    return signal.sosfilt(signal.butter(order, f, btype="low", fs=SR, output="sos"), x)


def hz(note):
    return 440.0 * 2 ** ((note - 69) / 12)


def tt_(dur):
    return np.arange(int(dur * SR)) / SR


# ------------------------------------------------------------------ score

def pad(notes, start, end, gain, bright=600, attack=1.5, release=1.5, detune=0.004):
    """A held chord from film time `start` to `end`."""
    i0, i1 = int(start * SR), int(min(end + release, TOTAL) * SR)
    tt = t[i0:i1] - start
    x = np.zeros_like(tt)
    for n in notes:
        f = hz(n)
        for d in (-detune, 0, detune):
            x += signal.sawtooth(2 * np.pi * f * (1 + d) * tt + rng.uniform(0, 6.28)) / 3
    x = lowpass(x, bright, 2) / len(notes)
    e = np.minimum(1, tt / attack) * np.clip((end + release - start - tt) / release, 0, 1)
    out = x * e * gain
    L[i0:i1] += out
    R[i0:i1] += lowpass(np.roll(out, 240), bright * 1.2)


def pluck(note, at, gain, pan=0.0, dur=1.6, bright=3000):
    tt = tt_(dur)
    f = hz(note)
    x = sum(np.sin(2 * np.pi * f * m * tt) * np.exp(-tt * (2.5 + 2 * m)) / m for m in (1, 2, 3, 4))
    add(lowpass(x, bright) * np.minimum(1, tt / 0.003) * gain, at, 1.0, pan)


# In film time, one chord per segment (timeline.SEGMENTS). D minor: the
# workshop at work; a suspended question over the finished -O3 block; the
# agent's bright G; doubt; the bench wakes on F; the proof resolves to D major.
F_ACCEPT = to_film(BEAT["accept"])
S = [seg[0][1] for seg in SEGMENTS]  # where each segment starts, in film time
pad([38, 45, 50, 53, 57], 0.0, S[1] + 0.4, 0.20, bright=520, attack=2.2)            # Dm9-ish
pad([38, 45, 50, 55, 57], S[1], S[2], 0.17, bright=480, attack=0.8)                 # Dsus4: why stop here?
pad([43, 50, 55, 59, 62], S[2], S[3], 0.17, bright=1100, attack=0.4)                # G: the agent
pad([45, 52, 57, 60, 64], S[3], S[4], 0.16, bright=600, attack=0.3, release=0.4)    # Am: but is it correct?
pad([41, 48, 53, 57, 60], S[4], S[5], 0.18, bright=800, attack=0.5, release=0.4)    # F: the bench wakes
pad([45, 52, 57, 60, 64], S[5], F_ACCEPT, 0.16, bright=700, attack=0.4, release=0.3)  # suspense
pad([38, 45, 50, 54, 57, 62], F_ACCEPT, S[7], 0.22, bright=900, attack=0.15, release=1.5)  # D major
pad([26, 38], S[6], S[7], 0.12, bright=160, attack=1.5, release=1.0)                # the theorem

# the workshop's pulse: a soft pluck ostinato in shots 1 and 7, sparser in 2
for a, b, notes, step in [(0.4, 8.0, [62, 65, 69, 65], 0.5), (8.0, 12.0, [62, 65, 69, 65], 1.0),
                          (44.0, 53.0, [62, 66, 69, 74], 0.375)]:
    k, x = 0, a
    while x < b:
        pluck(notes[k % 4], x, 0.07, pan=0.3 * np.sin(k), bright=2200)
        x += step
        k += 1
# the agent's arpeggio as it works
x = BEAT["ai_build"]
for k in range(16):
    pluck([67, 71, 74, 79][k % 4] + 12, x + k * 0.125, 0.05, pan=0.4, dur=0.6, bright=5000)

# room tone and the belt's motor
air = lowpass(rng.normal(0, 1, N), 700) * 0.010
L += air
R += lowpass(rng.normal(0, 1, N), 700) * 0.010
motor = bandpass(rng.normal(0, 1, N), 90, 400) * 0.05 + np.sin(2 * np.pi * 59 * t) * 0.012
L += motor * 0.7
R += motor

# ------------------------------------------------------------------ effects


def bell(f, dur, gain):
    tt = tt_(dur)
    x = sum(np.sin(2 * np.pi * f * m * tt) * np.exp(-tt * d) * a
            for m, d, a in [(1, 3, 1), (2.01, 5, 0.4), (3.0, 8, 0.2), (4.2, 12, 0.1)])
    return x * gain * np.minimum(1, tt / 0.004)


def blip(f, gain, dur=0.08, square=True):
    tt = tt_(dur)
    w = np.sign(np.sin(2 * np.pi * f * tt)) if square else np.sin(2 * np.pi * f * tt)
    return w * np.exp(-tt * 40) * gain * 0.4


def clink(gain):
    """Hammer on a machine-code block: a short inharmonic ring and a thud."""
    tt = tt_(0.5)
    base = rng.uniform(1700, 2100)
    ring = sum(np.sin(2 * np.pi * base * m * tt) * np.exp(-tt * d) for m, d in [(1, 18), (1.47, 24), (2.09, 30), (2.76, 40)]) / 4
    thud = np.sin(2 * np.pi * 110 * tt * (1 + np.exp(-tt * 40))) * np.exp(-tt * 30)
    hit = bandpass(rng.normal(0, 1, len(tt)), 2000, 9000) * np.exp(-tt * 120)
    return (ring * 0.6 + thud * 0.5 + hit * 0.4) * gain


def whoosh(dur, gain, f0=300, f1=3000):
    n = int(dur * SR)
    x = rng.normal(0, 1, n + 4096)
    out = np.zeros(n)
    seg = 1024
    for i in range(0, n, seg):
        f = f0 * (f1 / f0) ** (i / n)
        out[i:i + seg] = bandpass(x[i:i + seg + 2048], f * 0.7, min(f * 1.4, 20000))[:len(out[i:i + seg])]
    return out * np.sin(np.pi * np.arange(n) / n) ** 2 * gain


def slide(dur, gain):
    tt = tt_(dur)
    return bandpass(rng.normal(0, 1, len(tt)), 300, 2200) * np.sin(np.pi * tt / dur) ** 1.5 * gain


def impact(gain, low=60):
    tt = tt_(1.4)
    thump = np.sin(2 * np.pi * low * tt * (1 + np.exp(-tt * 30))) * np.exp(-tt * 7)
    crack = bandpass(rng.normal(0, 1, len(tt)), 800, 6000) * np.exp(-tt * 40)
    return (thump * 0.9 + crack * 0.35) * gain


def servo(dur, f0, f1, gain):
    tt = tt_(dur)
    f = f0 + (f1 - f0) * (tt / dur)
    x = signal.sawtooth(2 * np.pi * np.cumsum(f) / SR) * 0.3 + bandpass(rng.normal(0, 1, len(tt)), 400, 3000) * 0.5
    return lowpass(x, 2500) * np.sin(np.pi * tt / dur) ** 0.5 * gain


def typing(a, b, rate, gain, pan):
    x = a
    while x < b:
        n = int(0.03 * SR)
        c = rng.normal(0, 1, n) * np.exp(-np.arange(n) / SR * 260)
        add(bandpass(c, 1800, 7000) * gain * rng.uniform(0.6, 1.0), x, 1.0, pan)
        x += rng.exponential(1 / rate) + 0.03


def active(at):
    """Only the sounds of what is on screen: streams in shots 1-2 and 7-8."""
    s = story.visible_stream(at)
    return s is not None or at < shot("gate_reject")[0]


# hammer strikes, panned with the Compiler (left of centre)
for st in story.strikes():
    near = shot("build_bug")[0] <= st < shot("gate_reject")[1]
    add(clink(0.30 if near else 0.16), st, 1.0, -0.35)
# sheets fluttering down; blocks sliding onto the belt
for a, b, key in story.sheets():
    add(whoosh(0.55, 0.05 if key != "rust" else 0.09, 1500, 500), a - 0.55, 1.0, -0.5)
for sname in ("s1", "s7"):
    for a, b, p, who, key in story.BUILDS[sname]:
        if story.visible_stream(p) == sname or (sname == "s1" and p < 8.0):
            add(slide(0.6, 0.05), p, 1.0, -0.2)
add(slide(0.6, 0.10), BEAT["bug_push"], 1.0, -0.2)
# the -O3 block is done: one low, open knock
add(impact(0.14, low=52), BEAT["bug_built"], 1.0, -0.3)

# the Checker rises; the bench powers up
add(servo(1.3, 90, 220, 0.20), BEAT["checker_up"], 1.0, 0.2)
for i, n in enumerate([65, 72, 77]):
    add(bell(hz(n + 12), 1.4, 0.07), BEAT["checker_up"] + 1.2 + 0.08 * i, 1.0, 0.2)
# the scan: a tick per line; the capability dissolves at dealloc
for k, at in enumerate([BEAT["scan0"], BEAT["dealloc"], BEAT["reject"]]):
    add(blip(1800 + 200 * k, 0.12, square=False), at, 1.0, 0.25)
tt = tt_(0.6)
add(sum(np.sin(2 * np.pi * f * tt * (1 - 0.4 * tt)) for f in (2600, 3300, 4100)) * np.exp(-tt * 6) * 0.05, BEAT["dealloc"], 1.0, 0.3)
# rejected: an impact and a two-note buzzer
add(impact(0.75), BEAT["reject"])
for k in range(2):
    add(blip(150, 0.55, 0.22), BEAT["reject"] + 0.05 + 0.28 * k, 1.0, 0.2)
add(slide(0.7, 0.08), 21.0, 1.0, 0.2)  # the block sinks
add(servo(0.8, 160, 120, 0.08), BEAT["turn"], 1.0, -0.3)  # the Compiler turns

# the AI agent: whoosh in, hover hum, scan shimmer, build sparkle
add(whoosh(1.2, 0.35, 3500, 300), BEAT["ai_in"] - 0.2, 1.0, 0.6)


def hum(a, b, gain):
    """The agent's hover hum, from film time a to b."""
    i0, i1 = int(a * SR), int(b * SR)
    tt = t[i0:i1] - a
    x = (np.sin(2 * np.pi * 220 * tt + 0.3 * np.sin(2 * np.pi * 3 * tt)) * 0.3
         + bandpass(rng.normal(0, 1, len(tt)), 800, 2500) * 0.3)
    e = np.minimum(1, tt / 0.3) * np.clip((b - a - tt) / 0.3, 0, 1)
    L[i0:i1] += x * e * gain * 0.6
    R[i0:i1] += x * e * gain


hum(to_film(BEAT["ai_in"]), to_film(29.99), 0.05)            # the agent at work
hum(to_film(BEAT["pair_in"]), to_film(shot("lean")[0]), 0.05)  # beside the bench
hum(to_film(shot("together")[0]), TOTAL - 3.0, 0.035)
tt = tt_(BEAT["ai_build"] - BEAT["ai_scan"])
add(np.sin(2 * np.pi * (2400 + 300 * np.sin(2 * np.pi * 1.4 * tt)) * tt) * 0.04 * np.minimum(1, tt / 0.2)
    * np.clip((len(tt) / SR - tt) / 0.2, 0, 1), BEAT["ai_scan"], 1.0, -0.1)
add(servo(0.6, 140, 100, 0.06), 25.3, 1.0, -0.4)  # the Compiler's suspicious look

# the bench compares both: typing, ticks, the sign, the chord
typing(BEAT["pair_in"] + 0.6, BEAT["pair_scan"] + 0.8, 14, 0.22, 0.3)
add(slide(1.6, 0.12), BEAT["pair_in"], 1.0, 0.0)
x = BEAT["pair_scan"]
while x < BEAT["equiv"] - 0.1:
    add(blip(1900, 0.06, square=False), x, 1.0, 0.1)
    x += 0.2
add(whoosh(0.6, 0.15, 600, 2400), BEAT["equiv"] - 0.3)
for i, n in enumerate([62, 66, 69, 74, 78]):
    add(bell(hz(n + 12), 3.0, 0.16), BEAT["accept"] + i * 0.07, 1.0, -0.4 + 0.2 * i)

# the theorem: a slow warm swell and one low bell
add(bell(hz(50), 5.0, 0.18), shot("lean")[0] + 0.4)

# together: every block that clears the bench chimes
for k, at in enumerate(story.gate_passes(story.BUILDS["s7"])):
    if shot("together")[0] <= at < END - 1.5:
        add(bell(hz([74, 78, 81, 86][k % 4] + 12), 1.2, 0.06), at, 1.0, 0.25)

# end card: the name opens
e0 = shot("endcard")[0]
add(whoosh(1.0, 0.18, 300, 2600), e0 + 1.2)
tt = tt_(4.0)
add(np.sin(2 * np.pi * 36.7 * tt) * np.exp(-tt * 1.1) * 0.45, e0 + 1.8)
for i, n in enumerate([62, 69, 74, 78, 81]):
    add(bell(hz(n + 12), 3.2, 0.11), e0 + 1.8 + i * 0.06, 1.0, -0.4 + 0.2 * i)

# ------------------------------------------------------------------ master

fade = env([(0, 0), (0.6, 1), (TOTAL - 2.2, 1), (TOTAL, 0)])
mix = np.stack([L, R], 1) * fade[:, None]
mix /= np.max(np.abs(mix)) + 1e-9
mix = np.tanh(mix * 2.4) / np.tanh(2.4) * 0.89

# The narration (voice.py, Kokoro-82M): the score and the workshop duck under it.
vj = os.path.join(OUT, "voice", "voice.json")
if os.path.exists(vj):
    meta = json.load(open(vj))
    voice = np.zeros(N)
    duck = np.zeros(N)
    for ln in meta["lines"]:
        with wave.open(os.path.join(OUT, "voice", ln["wav"])) as w:
            raw = w.readframes(w.getnframes())
            width = w.getsampwidth()
        x = np.frombuffer(raw, dtype={2: np.int16, 4: np.int32}[width]).astype(np.float64) / (2 ** (8 * width - 1))
        x = signal.resample_poly(x, SR, meta["rate"])
        # level each line by the loudness of its speech, not its peak: one sharp
        # consonant would otherwise turn a whole line down
        fr = x[: len(x) // 2400 * 2400].reshape(-1, 2400)  # 50 ms frames
        e = np.sqrt((fr ** 2).mean(1))
        x = x / (np.sqrt((e[e > 0.1 * e.max()] ** 2).mean()) + 1e-9) * 0.16
        i = int(ln["at"] * SR)
        x = x[: N - i]
        voice[i:i + len(x)] += x
        duck[max(i - SR // 5, 0):i + len(x) + SR // 4] = 1.0
    k = np.ones(int(0.25 * SR)) / int(0.25 * SR)
    duck = np.convolve(duck, k, mode="same")  # 250 ms ramps
    mix *= (0.5 * (1 - 0.65 * duck))[:, None]  # the score sits under the voice, lower still while it speaks
    voice = signal.lfilter(*signal.butter(2, 80, "highpass", fs=SR), voice)
    mix += voice[:, None] * 0.95
    mix = np.tanh(mix * 1.3) / np.tanh(1.3) * 0.95
    mix *= min(1.0, 0.95 / np.max(np.abs(mix)))  # no peak above -0.45 dBFS
else:
    print("no narration:", vj, "(run voice.py)")
path = os.path.join(OUT, "soundtrack.wav")
with wave.open(path, "wb") as w:
    w.setnchannels(2)
    w.setsampwidth(2)
    w.setframerate(SR)
    w.writeframes((mix * 32767).astype(np.int16).tobytes())
print("wrote", path)
