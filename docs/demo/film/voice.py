"""Read the captions aloud with Kokoro-82M (Apache-2.0, github.com/hexgrad/kokoro).

    python voice.py OUT_DIR        # needs: pip install kokoro==0.9.4 soundfile

Writes OUT_DIR/voice/NN.wav (24 kHz mono, one per caption and per
timeline.VOICE_ONLY line) and
OUT_DIR/voice/voice.json ({"lines": [{"wav", "at", "dur", "text"}]}, film
seconds), which audio.py mixes under the captions. The model and the voice are
fetched from Hugging Face at a pinned revision and checked by SHA-256.
Kokoro has no sampling step, so the same text gives the same audio.
"""

import hashlib
import json
import os
import sys

import numpy as np
import soundfile as sf
from huggingface_hub import hf_hub_download
from kokoro import KModel, KPipeline

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from timeline import CAPTIONS, VOICE_ONLY  # noqa: E402

OUT = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(__file__), "..", "out"))
REPO = "hexgrad/Kokoro-82M"
REV = "f3ff3571791e39611d31c381e3a41a3af07b4987"
VOICE = "af_heart"
SPEED = 1.08
LEAD = 0.15  # the voice starts this long after its caption appears
FILES = {
    "config.json": "5abb01e2403b072bf03d04fde160443e209d7a0dad49a423be15196b9b43c17f",
    "kokoro-v1_0.pth": "496dba118d1a58f5f3db2efc88dbdc216e0483fc89fe6e47ee1f2c53f18ad1e4",
    f"voices/{VOICE}.pt": "0ab5709b8ffab19bfd849cd11d98f75b60af7733253ad0d67b12382a102cb4ff",
}
# How a caption is said, where its spelling would be misread.
SAY = {
    "the 1950s": "the nineteen-fifties",
    "NoCompiler": "No Compiler",
    "2.6×": "two point six times",
}


def fetch(name):
    p = hf_hub_download(REPO, name, revision=REV)
    h = hashlib.sha256(open(p, "rb").read()).hexdigest()
    if h != FILES[name]:
        sys.exit(f"{name}: sha256 {h}, expected {FILES[name]}")
    return p


def spoken(text):
    for a, b in SAY.items():
        text = text.replace(a, b)
    return text


def main():
    model = KModel(repo_id=REPO, config=fetch("config.json"), model=fetch("kokoro-v1_0.pth")).eval()
    pipe = KPipeline(lang_code="a", repo_id=REPO, model=model)
    voice = fetch(f"voices/{VOICE}.pt")
    d = os.path.join(OUT, "voice")
    os.makedirs(d, exist_ok=True)
    lines = []
    # A caption that does not end a sentence is read together with the next
    # one, as one utterance: read apart, each half gets its own falling close.
    groups = []
    for a, b, text in CAPTIONS:
        if groups and not groups[-1][-1][2].rstrip().endswith((".", "?", "!", ":")):
            groups[-1].append((a, b, text))
        else:
            groups.append([(a, b, text)])
    groups += [[(a - LEAD, a - LEAD, text)] for a, text in VOICE_ONLY]
    for i, group in enumerate(groups):
        a, b = group[0][0], group[-1][1]
        text = " ".join(spoken(t) for _, _, t in group)
        x, words, off = [], [], 0.0
        for r in pipe(text, voice=voice, speed=SPEED):
            x.append(r.audio.numpy())
            words += [(w.text, off + w.start_ts) for w in r.tokens if w.start_ts is not None]
            off += len(r.audio) / 24000
        x = np.concatenate(x)
        nz = np.nonzero(np.abs(x) > 0.01)[0]
        lead = max(nz[0] - 240, 0)
        x = x[lead: nz[-1] + 2400]  # trim to 10 ms before, 100 ms after
        wav = f"{i:02d}.wav"
        sf.write(os.path.join(d, wav), x, 24000)
        at = a + LEAD
        lines.append({"wav": wav, "at": at, "dur": len(x) / 24000, "text": text})
        print(f"{at:6.2f}-{at + len(x) / 24000:6.2f} (caption to {b:5.2f})  {text}")
        # where each continuation caption's first word is spoken: set its start there
        k = 0
        for prev, (_, _, t) in zip(group, group[1:]):
            k += len(spoken(prev[2]).split())
            ts = [w for w in words if w[0].strip(".,:;?!")][k][1]
            print(f"        '{t[:24]}…' is spoken from {at + ts - lead / 24000:6.2f}")
    json.dump({"rate": 24000, "lines": lines}, open(os.path.join(d, "voice.json"), "w"), indent=1)


if __name__ == "__main__":
    main()
