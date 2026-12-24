"""Relink a separate pair of experimental libraries using the CMake build trees."""
import shlex
import shutil
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = "c7690e5a88017fce0ce806832256fcab92e676c3"
UNIT = "ql/methods/finitedifferences/operators/triplebandlinearop.cpp"


def relink(build, source, folder, generated):
    # Preserve the exact compiler flags, object order and SONAME. Never run
    # the generator's post-link commands or overwrite the original artifacts.
    raw = subprocess.check_output(["ninja", "-t", "commands", "ql_library"],
                                  cwd=build, text=True)
    commands = [shlex.split(line) for line in raw.splitlines()]
    compile_cmd, = [cmd for cmd in commands if cmd[-1] == str(source / UNIT)]
    member = compile_cmd[compile_cmd.index("-o") + 1]
    link, = [cmd for cmd in commands if "-shared" in cmd and member in cmd]
    link = link[2:link.index("&&", 2)]
    if "-Xlinker" in link:
        start = link.index("-Xlinker")
        if link[start + 1].startswith("--dependency-file="):
            del link[start:start+2]
    obj = folder / "triplebandlinearop.cpp.o"
    folder.mkdir(parents=True, exist_ok=True)
    subprocess.run([*compile_cmd[:compile_cmd.index("-MD")], "-I", HERE, "-c",
                    generated, "-o", obj], cwd=build, check=True)
    link[link.index(member)] = obj
    library = folder / "libQuantLib.so.1"
    link[link.index("-o")+1] = library
    subprocess.run(link, cwd=build, check=True)
    (folder / "libQuantLib.so").symlink_to(library.name)


if __name__ == "__main__":
    source, out, native, exp = (Path(p).resolve() for p in sys.argv[1:])
    if subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=source, text=True).strip() != PIN \
            or subprocess.check_output(["git", "status", "--porcelain"], cwd=source):
        raise ValueError(f"expected clean QuantLib at {PIN}")
    exp.mkdir(parents=True, exist_ok=False)
    generated = exp / "triple.cpp"
    subprocess.run([sys.executable, HERE / "generate.py", source, generated], check=True)
    relink(out / "build", source, exp / "arm", generated)
    relink(native, source, exp / "native", generated)

    # The Linux archive has the same PIC members as the original shared build.
    archive = exp / "arm/libQuantLib.a"
    shutil.copyfile(out / "original/lib/libQuantLib.a", archive)
    obj = exp / "arm/triplebandlinearop.cpp.o"
    subprocess.run(["llvm-ar", "rsD", archive, obj], check=True)
    if subprocess.check_output(["llvm-ar", "p", archive, obj.name]) != obj.read_bytes():
        raise ValueError("archive replacement failed")

    # Single-case runner without the repeated-case registrations.
    subprocess.run(["clang++", "-fuse-ld=lld", "europeanoption.o", "fdmlinearop.o",
                    "tests.o", "utilities.o", "-Lql", "-lQuantLib",
                    f"-Wl,-rpath,{native}/ql", "-o", exp / "native/price"],
                   cwd=native, check=True)
