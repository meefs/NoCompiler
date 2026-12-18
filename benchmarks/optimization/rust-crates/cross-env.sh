#!/usr/bin/env bash
# Source this file on an x86_64 Linux host with clang, lld and qemu-aarch64-static.
set -euo pipefail
export WORK=${WORK:-$HOME/work/nc-rust-fp}
export A64_SYSROOT="$WORK/debian/sysroot"
here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
mkdir -p "$WORK/debian/downloads" "$A64_SYSROOT"
while read -r hash package; do
    case "$package" in
        libc6*|linux-libc*) pool=c/cross-toolchain-base ;;
        libgcc*) pool=g/gcc-12-cross ;;
        *) continue ;;
    esac
    file="$WORK/debian/downloads/$package"
    if [[ ! -s $file ]]; then
        curl -fsSL "https://deb.debian.org/debian/pool/main/$pool/$package" -o "$file.tmp"
        mv "$file.tmp" "$file"
    fi
    printf '%s  %s\n' "$hash" "$file" | sha256sum --check --status
    ar p "$file" data.tar.xz | tar -xJ -C "$A64_SYSROOT"
done < "$here/../unzip/fetch.sha256"

export A64_DEMO_CLANG=${A64_DEMO_CLANG:-clang}
export CC="$WORK/a64-clang"
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_GNU_LINKER="$CC"
export RUNNER="$WORK/a64-qemu"
cat > "$CC" <<'WRAPPER'
#!/usr/bin/env bash
set -euo pipefail
lib="$A64_SYSROOT/usr/aarch64-linux-gnu/lib"
gcc="$A64_SYSROOT/usr/lib/gcc-cross/aarch64-linux-gnu/12"
exec "$A64_DEMO_CLANG" --target=aarch64-linux-gnu --sysroot="$A64_SYSROOT" -fuse-ld=lld \
    -B"$lib" -B"$gcc" -isystem "$A64_SYSROOT/usr/aarch64-linux-gnu/include" \
    -L"$lib" -L"$gcc" "$@"
WRAPPER
cat > "$RUNNER" <<'WRAPPER'
#!/usr/bin/env bash
set -euo pipefail
exec qemu-aarch64-static -L "$A64_SYSROOT/usr/aarch64-linux-gnu" "$@"
WRAPPER
chmod +x "$CC" "$RUNNER"
