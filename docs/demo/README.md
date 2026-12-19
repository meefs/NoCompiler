# NoCompiler demo film: Not Only Compilers

A 62-second 3D film, rendered in Blender (EEVEE), with captions read
aloud by [Kokoro](https://github.com/hexgrad/kokoro). The story is in [SCRIPT.md](SCRIPT.md). The production method follows the
[h5i film](https://github.com/nocompiler-dev/h5i/tree/main/docs/demo/film): every shot,
caption and sound is driven from one timeline, and the whole build is
deterministic.

A workshop. The Compiler, an old craftsman robot in a leather apron (a name
tag pops up: Compiler, 1951 –), turns sheets of source code into machine-code
blocks and ships them alone, past a dark inspection bench. He builds the
`-O3` block for a C function, dented and scratched. Why should optimization
stop there? An AI agent darts in, scans the block and builds a clean one less
than half its size. The Compiler squints: is it correct? The Checker
(NoCompiler, 2026 –) rises into the bench, and the bench proves the two
blocks equivalent. The camera finds the Lean theorem engraved on the bench's
base. At the end the Compiler and the agent work side by side, every block
passes the bench, and the word `NoCompiler` opens into `Not Only Compilers`.

| Time | Picture | Caption |
| --- | --- | --- |
| 0:00–0:09 | the Compiler builds alone; the bench is dark; tags point out the source code and the machine code | Since the 1950s, we've relied on compilers to turn source code into machine code. / To work for every program, compilers optimize by general, conservative rules. |
| 0:09–0:17 | the `rdpot.c` sheet; the Compiler builds its `-O3` block; a dissolve to the agent's entrance | But why should optimization stop at the compiler? |
| 0:17–0:28 | the agent scans the `-O3` block and builds one less than half its size | AI agents can edit machine code directly and find optimizations compilers miss. / Their code runs up to 2.6× faster than with standard compiler optimizations. |
| 0:28–0:32 | the Compiler squints | But how do we know the optimized code is correct? |
| 0:32–0:35 | the Checker rises into the bench | Our NoCompiler formally verifies that the optimized binary |
| 0:35–0:44 | both blocks on the bench, `≡`, green, `EQUIVALENT` | preserves the original behavior and is memory safe. |
| 0:44–0:49 | a raking light across the engraved theorem | These guarantees are backed by Lean 4 theorems. |
| 0:49–0:56 | both builders; every block through the bench | Go beyond compiler optimizations with AI and formal verification. |
| 0:56–1:02 | NoCompiler → Not Only Compilers | Narration: "No Compiler. Not Only Compilers." / Let AI Directly Edit and Optimize Binaries. / nocompiler.dev |

The action is authored on a 55-second "story" clock and cut into the film by
`SEGMENTS` in `film/timeline.py`. Each segment plays a stretch of story time at
its own pace, so captions get time to be read; the segments are not in story
order (the Checker's rise is played after the agent's work), and the story's
compiler-bug scenes are not used.

## 1. What is real and what is illustrated

`film/content.py` reads everything that appears as code from the repository at
build time.

- **The sheet in shot 2** is `benchmarks/equivalence/tflm/rdpot.c`, the C source
  of the blocks.
- **The `-O3` and AI blocks** are `benchmarks/equivalence/tflm/rdpot_O3.s` (Clang 15
  `-O3`, 12 instructions) and `rdpot_widened.s` (written by `gpt-6.2-sol`,
  8 instructions). [benchmarks/equivalence/tflm/README.md](../../benchmarks/equivalence/tflm/README.md)
  models them at 7.04 and 5.03 cycles on the SiFive U74 (−29%).
- **The equivalence** on the bench screen is a real run, in
  `benchmarks/equivalence/tflm`, with z3 as the solver:

  ```
  $ L=$(nocompiler equiv dev link rdpot_O3.s:rounding_divide_by_pot o3)
  $ R=$(nocompiler equiv dev link rdpot_widened.s:rounding_divide_by_pot ai)
  $ nocompiler equiv dev check-ranges --left $L --right $R --sext a0,a1 --range a1:0:31
  equal by the Rust checker (45 atoms, 54 values, 508.645971ms)
  ```

  The screen also names the Lean theorem `widened_equiv` in
  `benchmarks/equivalence/tflm/rdpot_Proof.lean`, which states the same equivalence.
- **The engraving** is the statement of `Fn.check_sound` from
  `lean/NoCompiler/ISA/RV64/Typed/Checker/Soundness.lean`: a function that passes the checker
  meets its typed contract.
- **The everyday blocks** in shots 1 and 7 are other functions from
  `examples/equivalence` (`sum`, `alias_l`, `copysum_l`, `diamonds_l`, `sumalign_l`,
  `MultiplyByQuantizedMultiplier`), and the other sheets are C and Rust from
  `examples/`.

Illustrated: the characters and their name tags, the workshop, the dents
and scratches on the Compiler's blocks and the AI block's size (both stand
for how much each version leaves to be desired, not for a measurement), and
the scan lines. The captions say NoCompiler verifies that the optimized binary
is memory safe, and that the guarantees rest on Lean 4 theorems: the
equivalence on screen is stated as `widened_equiv`, and memory safety comes
from the checker whose soundness is `Fn.check_sound`. The screen shows only
the equivalence run.
The `<function>: checked` lines on the screen in shot 7 are in the checker's
output format but were not produced by a run.

The caption "up to 2.6× faster" is the
benchmark's best result: `fix16_sadd` on the SiFive U74, 8.0 → 3.0 modeled
cycles (−62%, 2.67×; see the README and the
[blog post](../blog/ai-optimize-beyond-o3.md)). The cycles come from a model of
the core, not from a measurement. The blocks on screen
are the `RoundingDivideByPOT` pair, because its code is in `benchmarks/equivalence/tflm`.

Changes from the script: the human hands at the start and end are left out
(the sheets come down a chute instead).

## 2. Building

`film/build.sh` runs the whole pipeline.

| Step | File | Output |
| --- | --- | --- |
| Timing | `film/timeline.py` | Shot times, captions, name tags and story beats, and the segments that cut the story into the film, shared by every step |
| Choreography | `film/story.py` | When sheets land, when the hammer strikes, where each block is |
| Content | `film/content.py` | The code on blocks, sheets, the screen and the engraving, read from the repo |
| Assets | `film/assets.py` | `out/polyhaven/`: CC0 textures and props, every URL and SHA-256 pinned in `film/assets.lock.json` |
| Textures | `film/textures.py` | `out/tex/`: block faces, sheets, the theorem, and the bench screen per frame (Pillow) |
| Characters | `film/robots.py` | The Compiler, the AI agent and the Checker, posed by two-bone IK |
| 3D frames | `film/scene.py` | `out/frames/NNNN.png`. It builds the workshop and drives everything from `update(t)` |
| Narration | `film/voice.py` | `out/voice/`: each caption read by Kokoro-82M (voice `af_heart`), model pinned by revision and SHA-256; a sentence split over two captions is read as one utterance |
| Soundtrack | `film/audio.py` | `out/soundtrack.wav`: the score and every sound, synthesized, ducked under the narration |
| Finish | `film/compose.py` | `out/nocompiler-demo.mp4`: lens effects, bloom, grain, name tags (at the anchors scene.py writes to `out/anchors/`), captions, the end card, the audio |

```bash
PY=python3.12 TTS_PY=out/tts-venv/bin/python film/build.sh --publish   # ~3 h on one A10G; copies the MP4 to media/demo/
blender -b --factory-startup -P film/scene.py -- out --stills 15.3,42 --pct 50 --samples 16 --no-blur  # quick 3D stills
blender -b --factory-startup -P film/scene.py -- out --anchors                                          # only the name tags' anchors
python3 film/compose.py out --still 15.3,62                                                               # finished stills
python3 film/contact.py sheet.png out/stills/*.png                                                        # a contact sheet
```

You need Blender 5.x and a Python with `pillow numpy scipy fonttools
imageio-ffmpeg`; the narration needs `kokoro==0.9.4 soundfile` (and
PyTorch; the CPU build is enough), in the same Python or the one `TTS_PY`
names. The fonts are the site's, Archivo and IBM Plex Mono, fetched
from google/fonts at a pinned commit and checked by SHA-256; DejaVu Sans Mono
fills in the symbols Plex lacks (`∀`, `∃`, `≡`), and `NOC_FILM_SYMBOLS` points
elsewhere if it is not at the Fedora path. `out/` is git-ignored.

## 3. Credits

Everything the film downloads is CC0 (public domain), OFL or Apache-2.0.

- Textures from [Poly Haven](https://polyhaven.com): `concrete_floor_worn_001`
  (floor), `factory_brick` (walls), `wood_table_001` (benches and crate),
  `metal_plate` (the inspection bench), `rusty_metal_02` (the Compiler's paint).
- Models from [Poly Haven](https://polyhaven.com): `metal_tool_chest`,
  `steel_frame_shelves_03`, `drill_press_01`, `Barrel_01`, `cardboard_box_01`,
  `caged_hanging_light`.
- Voice: [Kokoro-82M](https://huggingface.co/hexgrad/Kokoro-82M) (Apache-2.0),
  voice `af_heart`.
- Fonts: [Archivo](https://fonts.google.com/specimen/Archivo) and
  [IBM Plex Mono](https://fonts.google.com/specimen/IBM+Plex+Mono) (OFL).

The robots, the conveyor, the inspection bench, the blocks and the room are
built in `scene.py` and `robots.py`.
