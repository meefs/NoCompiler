# AArch64 shared-library proof coverage

The deliverables in `~/work/bench-d/{nav2,fastcdr,gstreamer}/` are patched
AArch64 ET_DYN libraries. Each has an in-place equivalence receipt in the
corresponding `proofs/` directory. The receipt binds the original and patched
ELF hashes and checks that the images agree outside the listed regions.
Addresses are half-open link-time ranges. “Whole” means function entry to
return. “Part” gives the region-level proof boundary and its location in the
owning function. See the library READMEs for preconditions and test results.

## [Nav2](nav2/README.md)

| Patched library | Region | Owning function | Proof coverage |
| --- | --- | --- | --- |
| `libnav2_costmap_2d_core.so` | `0xedb10:0xedb74` | `CostmapLayer::updateWithMax` | Part, scalar row/column merge loop nest using a shared cell index, after the PLT calls through the epilogue entry |
| same | `0xedbf0:0xedc58` | `CostmapLayer::updateWithMaxWithoutUnknownOverwrite` | Part, row/column maximum loop nest through the epilogue entry |
| same | `0xedccc:0xedd18` | `CostmapLayer::updateWithTrueOverwrite` | Part, row/column copy loop nest through the epilogue entry |
| same | `0xedde0:0xede30` | `CostmapLayer::updateWithOverwrite` | Part, row/column conditional copy loop nest through the epilogue entry |
| same | `0xedeb0:0xedf30` | `CostmapLayer::updateWithAddition` | Part, row/column saturating-add loop nest through the epilogue entry |
| `liblayers.so` | `0xe05a8:0xe05b8` | `InflationLayer::updateCosts` | Part, known-cell cost store inside the inflation loop |
| same | `0x122320:0x122350` | `ObstacleLayer::raytraceFreespace` | Part, inlined x-major 2D Bresenham iteration |
| same | `0x122468:0x12249c` | `ObstacleLayer::raytraceFreespace` | Part, inlined y-major 2D Bresenham iteration |
| same | `0x155f48:0x155f8c` | `VoxelLayer::updateBounds` | Part, voxel column update and marked-population threshold loop in inlined `markVoxelInMap` |
| `libvoxel_grid.so` | `0x28ac:0x28d8` | `VoxelGrid::clearVoxelLineInMap` | Part, first marked-population threshold loop in inlined `ClearVoxelInMap::operator()` on the z-major path |
| same | `0x28d8:0x2908` | `VoxelGrid::clearVoxelLineInMap` | Part, unknown-population threshold loop after the column clear on the z-major path |
| same | `0x2934:0x2948` | `VoxelGrid::clearVoxelLineInMap` | Part, minor-axis correction in the z-major 3D Bresenham loop |
| same | `0x2fe4:0x3000` | `VoxelGrid::getVoxel` | Part, nonzero-cell classification replacing the inlined `numBits` count |
| same | `0x31dc:0x3204` | `VoxelGrid::getVoxelColumn` | Part, marked-population threshold loop |
| same | `0x3204:0x322c` | `VoxelGrid::getVoxelColumn` | Part, unknown-population threshold loop through the epilogue entry |
| `libnav2_smac_planner.so` | `0xb3edc:0xb3ee8` | `CostmapDownsampler::setCostOfCell` | Part, maximum accumulator update in the cell-sampling loop |
| same | `0xb3f40:0xb3f4c` | `CostmapDownsampler::setCostOfCell` | Part, minimum accumulator update in the cell-sampling loop |

## [Fast-CDR](fastcdr/README.md)

All four regions are in `libfastcdr.so.2.2.8`.

| Region | Owning function | Proof coverage |
| --- | --- | --- |
| `0xbca4:0xbcd0` | `Cdr::serialize_array(const int16_t*)` | Part, one byte-swapping iteration after the cursor load |
| `0x108d0:0x10924` | Internal helper at `0x10840`, called by `Cdr::serialize_array(const int32_t*)` | Part, one byte-swapping iteration after the cursor load |
| `0xe22c:0xe274` | `Cdr::deserialize_array(int16_t*)` | Part, one byte-swapping iteration after the cursor load |
| `0x10ce8:0x10d3c` | Internal helper at `0x10c60`, called by `Cdr::deserialize_array(int32_t*)` | Part, one byte-swapping iteration after the cursor load |

## [GStreamer](gstreamer/README.md)

| Patched library | Region | Owning function | Proof coverage |
| --- | --- | --- | --- |
| `libgstaudio-1.0.so.0` | `0x3f050:0x3f194` | `gst_audio_channel_mixer_mix_int16_interleaved_interleaved` | Whole |
| `libgstbase-1.0.so.0` | `0x7a488:0x7a4d4` | `gst_byte_reader_masked_scan_uint32` | Part, specialized `00 00 01` start-code scan loop |
| `libgstcodecparsers-1.0.so.0` | `0x811c0:0x811f0` | `nal_reader_get_ue` | Part, first one-bit extraction and branch after a successful refill |
| same | `0x81200:0x8122c` | `nal_reader_get_ue` | Part, one-bit extraction and branch inside the leading-zero loop |
| `libgstvideo-1.0.so.0` | `0x94f80:0x94ff0` | `video_converter_matrix8_table` | Whole |
| same | `0x8d1dc:0x8d278` | `video_chroma_up_h2_u8` | Whole |
| same | `0xe3260:0xe32b8` | `_backup_video_orc_resample_h_2tap_1u8_lq` | Whole, C fallback |
| same | `0x8d288:0x8d324` | `video_chroma_up_h2_u16` | Whole |
| same | `0xa9d54:0xa9e88` | `unpack_I420_10LE` | Whole |
| same | `0xaaaac:0xaabcc` | `unpack_I422_10LE` | Whole |
| same | `0xa9f40:0xa9f60` | `pack_I420_10LE` | Part, sample conversion in the luma loop |
| same | `0xb7044:0xb704c` | `pack_NV12_10LE40` | Part, paired byte stores in the luma packing loop |
| same | `0xb70e4:0xb70ec` | `pack_NV12_10LE40` | Part, paired byte stores in the chroma packing loop |
| same | `0xb6f10:0xb6f18` | `unpack_NV12_10LE40` | Part, alpha/luma stores in the unpack loop |
| same | `0xaf828:0xaf848` | `pack_P010_10LE` | Part, sample conversion in the luma loop |
| same | `0xaf3ac:0xaf3bc` | `unpack_P010_10LE` | Part, odd-pixel tail |
| same | `0xa6560:0xa6570` | `unpack_v210` | Part, alpha/luma stores inside the pixel-group unpack loop |
| same | `0xa6884:0xa6890` | `pack_v210` | Part, packed output stores in the pixel-group pack loop |
| same | `0xa7b2c:0xa7b54` | `unpack_GRAY16_LE` | Part, scalar tail setup and pixel loop through the return instruction entry |
| same | `0xa4e28:0xa4e54` | `pack_BGR` | Part, scalar remainder and overlap-fallback pixel loop through the return instruction entry |
| same | `0xa4d48:0xa4d78` | `unpack_BGR` | Part, scalar remainder and overlap-fallback pixel loop through the return instruction entry |

### GStreamer experimental-only SIMD slices

| Patched library | Region | Owning function | Slice audit |
| --- | --- | --- | --- |
| `libgstvideo-1.0.so.0` | `0xa4d00:0xa4d1c` | `unpack_BGR` | Experimental-only, eight-pixel SIMD loop from LD3 through branch to the remainder dispatch |
| same | `0xa4d8c:0xa4da8` | `unpack_BGR` | Experimental-only, sixteen-pixel SIMD main loop from LD3 through the back edge and exit padding |
| same | `0xa4bf4:0xa4c34` | `pack_RGB` | Experimental-only, entry setup and sixteen-pixel SIMD main loop through the branch to the remainder dispatch |
| same | `0xa4e98:0xa4ed8` | `pack_BGR` | Experimental-only, entry setup and sixteen-pixel SIMD main loop through the branch to the remainder dispatch |
| same | `0xa4f0c:0xa4f2c` | `pack_BGR` | Experimental-only, eight-pixel SIMD remainder loop through the branch to the scalar remainder |

The Nav2 NEON merge candidate and the pending candidates listed in the library
READMEs are outside this proof coverage.
