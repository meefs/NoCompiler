"""Shared timeline for the NoCompiler demo film.

Two clocks:

- story time: the action (motion, camera, screens, sound cues) is authored on
  this clock. `STORY`, `BEAT` and `shot()` are in story time.
- film time: what the viewer sees. `SHOTS`, `CAPTIONS`, `TOTAL` and `NFRAMES`
  are in film time.

`SEGMENTS` cuts the story into the film: each segment plays a stretch of story
time, at its own pace, and the segments need not be in story order. The film
tells the story of AI agents optimizing machine code past the compiler, so it
skips the story's compiler-bug scenes (the `build_bug` push and `gate_reject`
after the Checker rises) and shows the Checker rising only after the agent has
worked. Frames are 1-based like Blender's. See ../SCRIPT.md for the story.
"""

FPS = 24
W, H = 1920, 1080

# story-time shots: (name, start, end)
STORY = [
    ("workshop", 0.0, 8.0),       # the Compiler builds every block alone; the bench is empty
    ("build_bug", 8.0, 15.0),     # source in, the -O3 block out
    ("gate_reject", 15.0, 23.0),  # the Checker takes the bench (the rest is not in the film)
    ("optimize", 23.0, 30.0),     # the AI agent rebuilds the -O3 block, far smaller
    ("gate_accept", 30.0, 38.0),  # both blocks on the bench: equivalent, green
    ("lean", 38.0, 44.0),         # the theorem engraved on the bench's base
    ("together", 44.0, 50.0),     # both builders, every block through the bench
    ("endcard", 50.0, 55.0),      # NoCompiler -> Not Only Compilers
]

# The film, in order: each segment is a list of (story time, film time) knots,
# linear between them; a new segment is a cut.
SEGMENTS = [
    [(0.0, 0.0), (8.0, 9.5)],                                  # 1 the Compiler at work, since the 1950s
    [(8.0, 9.5), (10.3, 12.0), (12.2, 14.4), (13.4, 16.8)],    # 2 a C function in, the -O3 block out
    [(23.0, 16.8), (24.4, 18.4), (28.4, 28.4)],                # 3 the AI agent rebuilds it
    [(28.4, 28.4), (30.0, 31.6)],                              # 4 the Compiler's look
    [(15.0, 31.6), (17.3, 35.4)],                              # 5 the Checker rises
    [(30.0, 35.4), (38.0, 43.9)],                              # 6 both blocks on the bench: equivalent
    [(38.0, 43.9), (44.0, 48.9)],                              # 7 the theorem
    [(44.0, 48.9), (50.0, 55.9)],                              # 8 together
    [(50.0, 55.9), (55.0, 61.9)],                              # 9 the end card
]


def _segment(tf):
    for seg in SEGMENTS:
        if tf < seg[-1][1]:
            return seg
    return SEGMENTS[-1]


def _lerp(knots, x, src, dst):
    for k0, k1 in zip(knots, knots[1:]):
        if x <= k1[src] or k1 is knots[-1]:
            return k0[dst] + (x - k0[src]) * (k1[dst] - k0[dst]) / (k1[src] - k0[src])


def to_story(tf, near=None):
    """Film time -> story time. With `near` (film time), use near's segment,
    so a motion-blur sub-frame never jumps across a cut."""
    return _lerp(_segment(tf if near is None else near), tf, 1, 0)


def to_film(ts):
    """Story time -> film time, or None if the film does not show that moment."""
    for seg in SEGMENTS:
        if seg[0][0] <= ts <= seg[-1][0]:
            return _lerp(seg, ts, 0, 1)
    return None


def _shot_film(name, a, b):
    fa, fb = to_film(a), to_film(b)
    return fa, fb


SHOTS = [(n, *_shot_film(n, a, b)) for n, a, b in STORY]
TOTAL = SEGMENTS[-1][-1][1]
NFRAMES = round(TOTAL * FPS)
POSTER = 40.8  # film seconds: the bench says EQUIVALENT

# Cuts that dissolve instead (film time of the cut, seconds): the last frame
# before the cut fades out over the new shot. The rest are hard cuts.
DISSOLVES = [(16.8, 0.6)]   # the -O3 block -> the AI agent arrives

# Lower-third captions in film time: (start, end, text). compose.py fades them,
# voice.py reads them.
CAPTIONS = [
    (0.6, 5.7, "Since the 1950s, we've relied on compilers to turn source code into machine code."),
    (6.3, 11.7, "To work for every program, compilers optimize by general, conservative rules."),
    (12.2, 16.6, "But why should optimization stop at the compiler?"),
    (17.25, 22.6, "AI agents can edit machine code directly and find optimizations compilers miss."),
    (22.65, 28.3, "Their code runs up to 2.6× faster than with standard compiler optimizations."),
    (28.75, 31.55, "But how do we know the optimized code is correct?"),
    (32.2, 36.0, "Our NoCompiler formally verifies that the optimized binary"),
    (36.0, 42.8, "preserves the original behavior and is memory safe."),
    (44.2, 48.6, "These guarantees are backed by Lean 4 theorems."),
    (49.6, 54.8, "Go beyond compiler optimizations with AI and formal verification."),
]

# Narration with no caption (film time, text): the end card already shows the words.
VOICE_ONLY = [
    (56.9, "No Compiler. Not Only Compilers."),
]

# Name tags over the characters and, in shot 1, over the source and the machine
# code, in story time: (who, start, end, title, subtitle).
# scene.py writes where each one's anchor lands on screen; compose.py draws them.
TAGS = [
    ("compiler", 0.9, 7.2, "Compiler", "1951 –"),
    ("source", 1.6, 4.3, "Source code", ""),
    ("machine", 2.3, 4.3, "Machine code", ""),
    ("checker", 15.85, 17.25, "NoCompiler", "2026 –"),
    ("agent", 24.0, 27.6, "AI agent", "2020s –"),
]

# Story beats (story time) shared by scene.py, textures.py and audio.py.
BEAT = {
    "period": 2.0,
    "rust_sheet": 8.4,     # the Rust sheet lands on the bench
    "bug_build": 9.6,      # the Compiler starts hammering the block
    "bug_built": 12.0,
    "bug_pulse": 12.6,     # the `lw` line pulses red
    "bug_push": 13.6,
    "checker_up": 15.2,    # the Checker rises into the bench
    "scan0": 17.3,         # the block is under the arch; the scan starts
    "dealloc": 18.1,       # the capability disappears
    "reject": 18.9,        # rejected at `lw`
    "turn": 20.2,          # the Compiler turns to look
    "rebuild": 21.4,
    "ai_in": 23.2,         # the AI agent darts in
    "ai_scan": 24.6,
    "ai_build": 26.0,
    "ai_done": 28.0,
    "pair_in": 30.2,
    "pair_scan": 32.0,
    "equiv": 34.2,
    "accept": 34.8,
    "period2": 1.5,
}


def frame(t):
    """Film seconds -> 1-based frame number."""
    return int(round(t * FPS)) + 1


def shot(name):
    """A shot's (start, end) in story time."""
    for n, a, b in STORY:
        if n == name:
            return a, b
    raise KeyError(name)


def shot_at(t):
    """The shot at story time t."""
    for n, a, b in STORY:
        if a <= t < b:
            return n
    return STORY[-1][0]
