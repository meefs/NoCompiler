#!/usr/bin/env bash
# Transport each framed proof to independently linked images.
set -euo pipefail
archive=${1:?supply the output directory of build_thumb_archives.sh}
tool=${NOCOMPILER:-nocompiler}
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
tmp=$(mktemp -d)
tmp=$(realpath "$tmp")
trap 'rm -rf "$tmp"' EXIT

dot_candidate() {
    awk '/^\.size/ {for (i=0; i<7; ++i) print "    udf #0"}
         {gsub(/dot_prod_q15_candidate/, "arm_dot_prod_q15"); print}' \
        "$here/cmsis-dsp/candidates/dot_prod_q15.s"
}

reject_dot() {
    local rc=0
    sed "$1" "$tmp/patched.s" > "$tmp/broken.s"
    "${NOCOMPILER_TYPED:-$(dirname "$tool")/nocompiler-typed}" check "$tmp/broken.s" > "$tmp/reason" 2>&1 || rc=$?
    [[ $rc == 1 ]]
    grep -Fq "$2" "$tmp/reason"
}

# Check the same pinned contract against a type-safe arithmetic mutation.
# Uses the current replay's function, signature and certificate.
reject_arithmetic() {
    clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$tmp/wrong.s" -o "$tmp/wrong.o"
    ld.lld -Ttext=0x40000 -e "$fn" "$tmp/wrong.o" -o "$tmp/wrong.elf"
    "${NOCOMPILER_TYPED:-$(dirname "$tool")/nocompiler-typed}" check "$tmp/wrong.s" \
        --image "$tmp/wrong.elf" --export-lean "$tmp/wrong.lean"
    local rc=0
    NOCOMPILER_ANNOTATIONS_SHA256="$signature" \
    NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
        "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/wrong.o:$fn" \
        --annotations "$original,$tmp/wrong.s" --property refinement \
        --cert "$here/$cert.rel" > "$tmp/wrong.json" || rc=$?
    [[ $rc == 1 ]]
    jq -e --arg what "$1" --arg seg "$2" '.typed and .status == "unknown" and .first_failure.what == $what and
        .first_failure.seg == $seg and .optimization_verified == false' "$tmp/wrong.json"
}

# The same machine code and relational certificate must also work with
# either input as destination. The aliased pair owns one writable borrow.
mult_aliases() (
    local alias version digest dir
    for alias in x y; do
        case "$alias" in
            x) digest=14c1b1834c8759331bfcc2fcd9ea1c0c54ccef590e0cb51c7d06e4cb95af761c ;;
            y) digest=b3bd6398410872809759613511a58d516ce1d0d3501d2ddb77c66c3a625bba64 ;;
        esac
        dir="$proof/destination-$alias"
        mkdir "$dir"
        for version in original candidate; do
            sed -E "s/, z ↦ bytes\\[2\\*n\\] rw//; s/$alias ↦ bytes\\[2\\*n\\] ro/$alias ↦ bytes[2*n] rw/;s/where /where z = $alias, /" \
                "$here/cmsis-dsp/test/mult_$version.s" > "$dir/$version.s"
        done
        NOCOMPILER_ANNOTATIONS_SHA256="$digest" \
        NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
            "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/input-patched.o:$fn" \
            --keep "$dir" --annotations "$dir/original.s,$dir/candidate.s" --property refinement \
            --cert "$here/$cert.rel" > "$dir/report.json"
        jq -e --arg text "$text" '.status == "typed-code-proved" and .frame_condition_verified and
            .typed_image_binding.left.function_sha256 == $text and
            .audited_module.theorem == "RelCheck.placed_refinement"' "$dir/report.json"
        NOCOMPILER_PROOF_SHA256=$(jq -er .audited_module.olean_sha256 "$dir/report.json") \
            "$tool" proof bind "$dir" "$proof/original.elf:$fn" "$proof/in-place.elf:$fn" > "$dir/link.json"
    done
)

functions=() proofs=() members=()
replay() {
    local lib=$1 fn=$2 cert=$3 member address suffix proof
    if [[ $# == 5 ]]; then
        member=$4
        address=$5
    else
        member=$(jq -er --arg f "$fn" '[.regions[] | select(.function == $f)] |
        select(length == 1) | .[0].member' "$archive/$lib.json")
        address=$(jq -er --arg f "$fn" '.regions[] | select(.function == $f) | .firmware_start - .section_offset' "$archive/$lib.json")
    fi
    for suffix in '' -patched; do
        llvm-ar p "$archive/lib$lib$suffix.a" "$member" > "$tmp/input$suffix.o"
    done
    proof=$(mktemp -d "$(realpath "$archive")/$fn-proof.XXXXXXXX")
    cp "$tmp/input.o" "$tmp/input-patched.o" "$proof/"
    # Reuse the compiled proof on different left and right link layouts.
    export REUSE_ENTRY_L=$((address)) REUSE_ENTRY_R=$((address + 65536))
    export REUSE_ELF_L="$proof/original.elf" REUSE_ELF_R="$proof/relinked.elf"
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_L")" -u "$fn" -e "$fn" "$archive/lib$lib.a" -o "$REUSE_ELF_L"
    ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" -e "$fn" "$archive/lib$lib-patched.a" -o "$REUSE_ELF_R"
    # One certificate proof. Import its audited module at both deployments.
    local theorem=RelCheck.placed_refinement ext
    local original candidate signature text
    case "$fn" in
        arm_dot_prod_q15)
            original="$here/cmsis-dsp/test/dot_original.s"
            candidate="$tmp/annotated.s"
            dot_candidate > "$candidate"
            signature=519fe648b0b9b5ab278ba1215c18450415975a114beb834bb745eb80dbcab58f
            text=0954e022d47066a27556d5fb8970980c4a005b482b9dbba5228785b705223c34 ;;
        arm_mult_q15)
            original="$here/cmsis-dsp/test/mult_original.s"
            candidate="$here/cmsis-dsp/test/mult_candidate.s"
            signature=69f1808c33b36f431569bb755d7e67af72eda51d597db59c74509fd59bb44f15
            text=e86691e265fe794ce7f3d12d948452afa8657e0dc51af82e3638566e33c5dc6c ;;
        arm_power_q15)
            original="$here/cmsis-dsp/test/power_original.s"
            candidate="$here/cmsis-dsp/test/power_candidate.s"
            signature=81942fdeb3210032696c97529188b7a098bce2c4ce69844ebe522bd9d288ee1b
            text=2dd325e0aa2ab37961cad4759ddf6ffd4dd031548e57d149d438f3a9bcdf1bbb ;;
        arm_s8_to_s16_unordered_with_offset)
            original="$here/cmsis-nn/cortex-m/test/s8_original.s"
            candidate="$here/cmsis-nn/cortex-m/test/s8_candidate.s"
            signature=fb731c632cf9f1a19fe7eea71b346936da54a29ce3ec16e115bc3a20160cc253
            text=518db9fcc7be11703eba1b9323a2f31fdebaea3d824faefde8fe72351ba2eca0 ;;
        *) return 1 ;;
    esac
    NOCOMPILER_ANNOTATIONS_SHA256="$signature" \
    NOCOMPILER_ORIGINAL_SHA256=$(sha256sum "$tmp/input.o" | cut -d' ' -f1) \
    "$tool" equiv prove "$tmp/input.o:$fn" "$tmp/input-patched.o:$fn" \
        --keep "$proof" --annotations "$original,$candidate" --property refinement \
        --cert "$here/$cert.rel" > "$tmp/report.json" || {
            jq -c '.error // .first_failure // .status' "$tmp/report.json" >&2
            exit 1
        }
    jq -e --arg text "$text" --arg f "$fn" --arg t "$theorem" 'select(.status == "typed-code-proved" and
        .proof == "total-left" and .theorem == $t and .frame_condition_verified and
        .typed_image_binding.placement_verified and .typed_image_binding.artifact_bytes_verified and
        .typed_image_binding.left.function_sha256 == $text) |
        {function:$f,proof,theorem}' "$tmp/report.json"
    # Pin both files to the current successful theorem audit before import.
    for ext in lean olean; do
        local key=source_sha256
        if [[ $ext == olean ]]; then key=olean_sha256; fi
        local digest
        digest=$(jq -er --arg key "$key" --arg t "$theorem" '.audited_module | select(.theorem == $t and .axioms) | .[$key]' "$tmp/report.json")
        [[ $digest == "$(sha256sum "$proof/Stage2.$ext" | cut -d' ' -f1)" ]]
    done
    (
        export REUSE_MODULE="$proof/Stage2.olean" REUSE_DIGEST="$digest" REUSE_MEMBER="$member" REUSE_FUNCTION="$fn"
        local absolute
        absolute=$(realpath "$archive")
        cd "$root"
        local test=(cargo test --locked --release -p nocompiler-rel --test archive_reuse -- --ignored)
        REUSE_REPORT="$proof/link-object.json" REUSE_L="$tmp/input.o" REUSE_R="$tmp/input-patched.o" "${test[@]}"
        REUSE_REPORT="$proof/link-archive.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
        # Different images can also occupy the same virtual addresses.
        export REUSE_ENTRY_R="$REUSE_ENTRY_L" REUSE_ELF_R="$proof/in-place.elf"
        ld.lld -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" -e "$fn" "$absolute/lib$lib-patched.a" -o "$REUSE_ELF_R"
        REUSE_REPORT="$proof/link-in-place.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
        # Bind the same text at the link-time addresses of ET_DYN images.
        # The theorem quantifies independently over both runtime load biases.
        ld.lld -shared -Ttext="$(printf '0x%x' "$REUSE_ENTRY_L")" -u "$fn" "$absolute/lib$lib.a" -o "$proof/original.so"
        ld.lld -shared -Ttext="$(printf '0x%x' "$REUSE_ENTRY_R")" -u "$fn" "$absolute/lib$lib-patched.a" -o "$proof/relinked.so"
        REUSE_ELF_L="$proof/original.so" REUSE_ELF_R="$proof/relinked.so" \
            REUSE_REPORT="$proof/link-shared.json" REUSE_L="$absolute/lib$lib.a" REUSE_R="$absolute/lib$lib-patched.a" "${test[@]}"
    )
    cp "$tmp/report.json" "$proof/report.json"
    if [[ $fn == arm_mult_q15 ]]; then mult_aliases; fi
    if [[ $lib == cmsis-dsp ]]; then
        functions+=("$fn")
        members+=("$member")
        proofs+=("$proof")
    fi
    if [[ $archive == "$tmp" ]]; then
        case "$fn" in
            arm_dot_prod_q15)
                sed '0,/smlald/s//smlalbb/' "$candidate" > "$tmp/wrong.s"
                reject_arithmetic "right register 12" "cut 0x10" ;;
            arm_mult_q15)
                sed 's/ssat r1, #16, r5, asr #15/ssat r1, #16, r5, asr #14/' "$candidate" > "$tmp/wrong.s"
                reject_arithmetic "right register 1" "cut 0x32" ;;
        esac
    else
        printf 'Reused audited module in %s\n' "$proof"
    fi
}
# All three proofs must apply to the very same pair of executable images.
combined() (
    local dir suffix fn i hex proof
    local roots=()
    [[ ${#functions[@]} == 3 ]]
    for fn in "${functions[@]}"; do roots+=(-u "$fn"); done
    archive=$(realpath "$archive")
    dir=$(mktemp -d "$archive/combined.XXXXXXXX")
    cd "$root"
    for suffix in '' -patched; do
        ld.lld -Ttext=0x8000878 -e arm_dot_prod_q15 "${roots[@]}" --gc-sections \
            "$archive/libcmsis-dsp$suffix.a" -o "$dir/library$suffix.elf"
        llvm-nm --defined-only "$dir/library$suffix.elf" > "$dir/symbols$suffix"
    done
    export REUSE_L="$archive/libcmsis-dsp.a" REUSE_R="$archive/libcmsis-dsp-patched.a"
    export REUSE_ELF_L="$dir/library.elf" REUSE_ELF_R="$dir/library-patched.elf" REUSE_COMBINED=1
    for i in "${!functions[@]}"; do
        fn=${functions[i]}
        proof=${proofs[i]}
        hex=$(awk -v f="$fn" '$2=="T" && $3==f {print $1}' "$dir/symbols")
        [[ $hex =~ ^[0-9a-fA-F]+$ && $hex == "$(awk -v f="$fn" '$2=="T" && $3==f {print $1}' "$dir/symbols-patched")" ]]
        export REUSE_ENTRY_L=$((16#$hex)) REUSE_ENTRY_R=$((16#$hex))
        export REUSE_FUNCTION="$fn" REUSE_MEMBER="${members[i]}" REUSE_MODULE="$proof/Stage2.olean"
        REUSE_DIGEST=$(jq -er .audited_module.olean_sha256 "$proof/report.json")
        export REUSE_DIGEST REUSE_REPORT="$dir/$fn.json"
        cargo test --locked --release -p nocompiler-rel --test archive_reuse -- --ignored
    done
    jq -es 'length == 3 and (map(.left.function) | unique | length) == 3 and
        (map([.left.image_sha256, .right.image_sha256]) | unique | length) == 1' "$dir"/arm_*.json
    printf 'Combined link reports in %s\n' "$dir"
)

# Rebuild the disassembled functions in CI. Pin the compiler output
# so a different baseline cannot accidentally exercise a different proof.
#   --dot-only            arm_dot_prod_q15 only
#   --fixtures            the four functions, then the combined link
#   --fixture NAME [OUT]  one function (dot, mult, power or s8); a CMSIS-DSP proof is
#                         copied to OUT/<function> for --combined (CI runs them in parallel)
#   --combined DIR        the combined link of the three CMSIS-DSP proofs in DIR
dot_lib() {
    fn=arm_dot_prod_q15
    dot_candidate > "$tmp/patched.s"
    for suffix in '' -patched; do
        src="$here/cmsis-dsp/test/dot_original.s"
        if [[ -n $suffix ]]; then src="$tmp/patched.s"; fi
        clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$src" -o "$tmp/$fn.o"
        if [[ -z $suffix ]]; then
            llvm-objcopy -O binary --only-section=.text "$tmp/$fn.o" "$tmp/original.bin"
            echo "0954e022d47066a27556d5fb8970980c4a005b482b9dbba5228785b705223c34  $tmp/original.bin" | sha256sum -c -
        fi
        llvm-ar rcsD "$tmp/libcmsis-dsp$suffix.a" "$tmp/$fn.o"
    done
}
dot() {
    dot_lib
    reject_dot 's/subs r4, #1/subs r4, #0/' '[loop-inv]'
    reject_dot 's/pop {r4, r5, r6, pc}/bx lr/' 'lr does not hold the return address'
    reject_dot '/pop/i\    str r3, [sp, #12]' 'popped pc does not hold the return address'
    reject_dot '/pop/i\    str r3, [sp]' 'r4 does not hold its entry value'
    reject_dot 's/    pop .*/    b .Lpad/;0,/    udf #0/s//.Lpad:\n    udf #0/' '[profile]'
    replay cmsis-dsp "$fn" cmsis-dsp/certs/dot_prod_q15 "$fn.o" 0x8000878
}
# name: library, function, sources, certificate
fixture_of() {
    case "$1" in
        mult) echo cmsis-dsp arm_mult_q15 cmsis-dsp/test/mult cmsis-dsp/certs/mult_typed ;;
        power) echo cmsis-dsp arm_power_q15 cmsis-dsp/test/power cmsis-dsp/certs/power_typed ;;
        s8) echo cmsis-nn arm_s8_to_s16_unordered_with_offset cmsis-nn/cortex-m/test/s8 \
            cmsis-nn/cortex-m/certs/s8_to_s16_unordered_with_offset ;;
        *) echo "unknown fixture $1" >&2; return 1 ;;
    esac
}
fixture_lib() {
    local lib=$1 fn=$2 base=$3 suffix src
    for suffix in '' -patched; do
        src=${base}_original.s
        if [[ -n $suffix ]]; then src=${base}_candidate.s; fi
        clang --target=thumbv7em-none-eabi -mcpu=cortex-m7 -c "$here/$src" -o "$tmp/$fn.o"
        llvm-ar rcsD "$tmp/lib$lib$suffix.a" "$tmp/$fn.o"
    done
}
fixture() {
    local spec
    spec=$(fixture_of "$1")
    set -- $spec
    fixture_lib "$1" "$2" "$3"
    replay "$1" "$2" "$4" "$2.o" 0x8001000
}
case $archive in
    --dot-only | --fixtures)
        mode=$archive
        archive=$tmp
        dot
        if [[ $mode == --fixtures ]]; then
            for name in mult power s8; do fixture "$name"; done
            combined
        fi
        exit 0 ;;
    --fixture)
        name=${2:?a fixture name}
        out=${3:-}
        archive=$tmp
        if [[ $name == dot ]]; then dot; else fixture "$name"; fi
        if [[ -n $out && ${#proofs[@]} == 1 ]]; then
            mkdir -p "$out"
            cp -r "${proofs[0]}" "$out/${functions[0]}"
        fi
        exit 0 ;;
    --combined)
        dir=$(realpath "${2:?the directory of the --fixture proofs}")
        archive=$tmp
        dot_lib
        for name in mult power; do
            spec=$(fixture_of "$name")
            # shellcheck disable=SC2086
            fixture_lib $spec
        done
        for fn in arm_dot_prod_q15 arm_mult_q15 arm_power_q15; do
            [[ -s $dir/$fn/Stage2.olean ]]
            functions+=("$fn") members+=("$fn.o") proofs+=("$dir/$fn")
        done
        combined
        exit 0 ;;
esac
replay cmsis-nn arm_s8_to_s16_unordered_with_offset cmsis-nn/cortex-m/certs/s8_to_s16_unordered_with_offset
replay cmsis-dsp arm_dot_prod_q15 cmsis-dsp/certs/dot_prod_q15
replay cmsis-dsp arm_power_q15 cmsis-dsp/certs/power_typed
replay cmsis-dsp arm_mult_q15 cmsis-dsp/certs/mult_typed
combined
