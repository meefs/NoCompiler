"""The film's choreography as data: when sheets arrive, when the Compiler
strikes, where every block is. scene.py poses from it and audio.py cues
from it, so a sound always lands on its frame. No bpy here.
"""

import math

from timeline import BEAT, shot

V_BELT = 0.6                  # m/s
Z_TOP = 0.92                  # bench and belt surface
X_A = -2.55                   # the Compiler's build spot
X_B = -1.90                   # the AI agent's build spot
Y_SPOT = -0.08
X_BELT0, X_BELT1 = -1.60, 5.10
X_GATE = 1.40
STRIKE = 0.36                 # seconds between hammer strikes
GENERIC = ["g0", "g1", "g2", "g3", "g4", "g5"]


def smooth(x):
    x = max(0.0, min(1.0, x))
    return x * x * (3 - 2 * x)


def ramp(t, a, b):
    return smooth((t - a) / (b - a)) if b > a else float(t >= a)


# ---------------------------------------------------------------- build windows
# (start, end, push, who, key): the builder hammers (or beams) in [start, end],
# then slides the block onto the belt at `push`.

def _stream(first_push, last_push, period, who, keys, offset=0):
    out = []
    k = 0
    p = first_push
    while p <= last_push + 1e-6:
        out.append((p - 1.6, p - 0.25, p, who, keys[(k + offset) % len(keys)]))
        p += period
        k += 1
    return out


S1 = _stream(-11.0 + 0.2, 7.2, 2.0, "compiler", GENERIC)           # shot 1 (and before it)
S7C = _stream(44.0 - 12.0 - 0.2, 56.0, 3.0, "compiler", GENERIC)   # shot 7: the Compiler
S7A = _stream(44.0 - 10.5 - 0.2, 56.0, 3.0, "ai", GENERIC, 3)      # shot 7: the AI agent
BUILDS = {
    "s1": S1,
    "bug": [(BEAT["bug_build"], BEAT["bug_built"], BEAT["bug_push"], "compiler", "bug")],
    "rebuild": [(BEAT["rebuild"], 23.4, 99.0, "compiler", "g1")],
    "s7": sorted(S7C + S7A),
}


def compiler_windows():
    w = [b for b in S1 + S7C] + BUILDS["bug"] + BUILDS["rebuild"]
    return sorted((a, b) for a, b, _, who, _ in w if who == "compiler")


def strikes():
    """Every hammer strike (the hammer hits the block), in seconds."""
    out = []
    for a, b in compiler_windows():
        t = a + STRIKE
        while t <= b:
            out.append(t)
            t += STRIKE
    return out


def sheets():
    """(arrive, leave, key): a sheet lands on the Compiler's stand, then slides off."""
    out = []
    for i, (a, b, p, who, key) in enumerate(S1 + S7C):
        out.append((a - 0.5, p + 0.15, ["c0", "c1", "c2", "c3"][i % 4]))
    out.append((BEAT["rust_sheet"], 15.0, "c1"))  # shot 2: the C source of the -O3 block
    return out


def belt_x(t, push, x0):
    """A block built at x0 and pushed at `push`: its x at time t (None: not yet pushed)."""
    if t < push:
        return x0
    k = ramp(t, push, push + 0.6)
    if t < push + 0.6:
        return x0 + (X_BELT0 - x0) * k
    return X_BELT0 + V_BELT * (t - push - 0.6)


def gate_passes(stream):
    """Times at which blocks of a stream cross the gate."""
    out = []
    for a, b, p, who, key in stream:
        out.append(p + 0.6 + (X_GATE - X_BELT0) / V_BELT)
    return out


def visible_stream(t):
    if t < shot("gate_reject")[0]:
        return "s1"
    if t >= shot("together")[0]:
        return "s7"
    return None
