#!/usr/bin/env python3
"""Recheck individual archive patches with default observations and no custom certificate."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

COMMAND = [os.environ.get("NOCOMPILER", "nocompiler"), "equiv"]


def inspect(selector):
    return json.loads(subprocess.check_output(COMMAND + ["object", "inspect", selector]))


def check(root, library, region, tmp):
    suffix = f":{region['member']}:{region['function']}"
    original = str(root / f"lib{library}.a") + suffix
    patched = str(root / f"lib{library}-patched.a") + suffix
    left, right = inspect(original), inspect(patched)
    offset = region["member_file_offset"] - left["member_file_offset"]
    size = region["size"]
    window = slice(offset, offset + size)
    code = bytes.fromhex(right["code"])[window]
    if offset < 0 or len(code) != size or code == bytes.fromhex(left["code"])[window]:
        raise ValueError(f"missing or unchanged patch in {original} at {offset}")
    source = tmp / "snippet.s"
    source.write_text(".byte " + ",".join(map(str, code)) + "\n")
    result = subprocess.run(COMMAND + [
        "prove", original, str(source), "--in-place", "--object-offset", str(offset),
        "--object-size", str(size), "--patched", str(tmp / "single.a"),
    ], capture_output=True, text=True)
    status = json.loads(result.stdout)["status"] if not result.returncode else "failed"
    print(json.dumps(dict(library=library, region=region, status=status,
                          exit_code=result.returncode, diagnostic=result.stderr)), flush=True)
    return status == "region-proved"


def main(root):
    success = True
    for library in ("cmsis-nn", "cmsis-dsp", "tflm-signal"):
        regions = json.loads((root / f"{library}.json").read_text())["regions"]
        if not regions:
            raise ValueError(f"empty manifest for {library}")
        for region in regions:
            with tempfile.TemporaryDirectory() as tmp:
                if not check(root, library, region, Path(tmp)):
                    success = False
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1])))
