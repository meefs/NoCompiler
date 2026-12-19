# NoCompiler demo film: story script

About 62 seconds, with captions read aloud (Kokoro-82M). The production method follows the [h5i film](https://github.com/nocompiler-dev/h5i/tree/main/docs/demo/film): rendered in Blender, with shots and captions held in a `timeline.py`.

Status: produced. The film is built by [film/build.sh](film/build.sh); [README.md](README.md) lists what is real on screen and where the film departs from this script.

## 1. Direction

- **The story is AI binary optimization, as on [nocompiler.dev](https://nocompiler.dev/).** Compilers have built our machine code since the 1950s. Why should optimization stop there? AI agents can edit machine code directly and go past `-O3`. NoCompiler is what makes that safe: it proves the optimized binary does what the original did, and that it is memory safe.
- **The compiler is a character, and not a villain or a fool.** The film does not say compilers are obsolete. It asks why optimization should stop at them. The compiler is a skilled old craftsman; the AI agent picks up where he leaves off.
- **Verification is the answer to a question, not a second story.** Memory safety appears once, as part of what NoCompiler proves about the agent's binary. There is no compiler bug in the film.
- **The pictures carry the metaphor and the captions state facts.** A viewer who reads only the captions should still learn what the tool does.
- **Metaphor and real artifacts share the frame.** The blocks show real assembly on their faces, and the bench's screen shows real CLI output.
- **The ending shows what the name means.** The word `NoCompiler` opens into `Not Only Compilers`. The compiler is no longer alone.

## 2. Characters

| Role | Look | Character |
|---|---|---|
| Compiler | An old craftsman robot at a workbench | Quiet and precise. He has built machine code alone for seventy years |
| AI agent | A small, quick, new robot | Fast and bold. It rewrites the compiler's machine code, and nobody trusts it yet |
| Checker (NoCompiler) | An inspector at the inspection bench. A Lean theorem is engraved on the bench's base | Proves that the agent's binary keeps the original's behavior and is memory safe |

## 3. Timeline

| # | Seconds | Shot | Picture | Caption |
|---|---|---|---|---|
| 1 | 0–9.5 | `workshop` | A workshop. Sheets of source code arrive without pause. The Compiler hammers them into machine-code blocks and ships them, alone. The inspection bench is dark. | Since the 1950s, we've relied on compilers to turn source code into machine code. / To work for every program, compilers optimize by general, conservative rules. |
| 2 | 9.5–17 | `build` | A sheet of C (`rounding_divide_by_pot`) lands. The Compiler builds its `-O3` block. The camera rests on the finished block's face. | But why should optimization stop at the compiler? |
| 3 | 17–28 | `optimize` | The AI agent darts in, scans the `-O3` block and builds a new one, less than half its size. | AI agents can edit machine code directly and find optimizations compilers miss. / Their code runs up to 2.6× faster than with standard compiler optimizations. |
| 4 | 28–32 | `look` | The Compiler squints at the agent's block. | But how do we know the optimized code is correct? |
| 5 | 32–35 | `checker` | The Checker rises into the inspection bench, and the bench lights up. | Our NoCompiler formally verifies that the optimized binary |
| 6 | 35–44 | `gate_accept` | Both blocks go onto the bench side by side. They merge at `≡` and pass in green; the screen says `EQUIVALENT`. | preserves the original behavior and is memory safe. |
| 7 | 44–49 | `lean` | The camera moves along the Lean theorem engraved on the bench's base. | These guarantees are backed by Lean 4 theorems. |
| 8 | 49–56 | `together` | A wide shot. The Compiler and the AI agent work side by side, and every block passes the bench before it ships. | Go beyond compiler optimizations with AI and formal verification. |
| 9 | 56–62 | `endcard` | The word `NoCompiler` opens into `Not Only Compilers`. | Narration: "No Compiler. Not Only Compilers." / Let AI Directly Edit and Optimize Binaries. / nocompiler.dev |

Directing notes:

- The Compiler's squint in shot 4 stands for the viewer's question: can an AI's rewrite be trusted? Shots 5–7 answer it.
- The Checker appears only after the question is asked; until then the bench is dark.

## 4. Real artifacts on screen

- **Shots 2–6:** `benchmarks/equivalence/tflm/rdpot.c`, and its Clang 15 `-O3` build `rdpot_O3.s` against `gpt-6.2-sol`'s rewrite `rdpot_widened.s` (TFLM `RoundingDivideByPOT`, 12 → 8 instructions). The bench screen shows a real equivalence run on that pair.
- **The 2.6× caption** is the benchmark's best result (`fix16_sadd` on the SiFive U74, 8.0 → 3.0 modeled cycles), not the pair on screen; see [README.md](README.md).
- **Shot 7:** the statement of `Fn.check_sound` (`lean/NoCompiler/ISA/RV64/Typed/Checker/Soundness.lean`).

## 5. Ideas considered and dropped

- **A compiler bug (safe Rust compiled to a use-after-free) as the opening.** It made NoCompiler look like a compiler-bug detector. Memory safety stays, as a property NoCompiler proves about the AI's binary.
- **"Compilers are obsolete."** Engineers would argue with it. The film asks why optimization should stop at the compiler instead.
- **A programmer writes a bug.** The viewer concludes "be more careful", and the need for NoCompiler does not come across.
- **Metaphorical captions** such as "All the world's code passes through one pair of hands." They blur the technical claims.
