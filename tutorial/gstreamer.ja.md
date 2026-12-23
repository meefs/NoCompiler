# チュートリアル 1：NoCompiler で GStreamer を最適化する

GStreamer の映像ライブラリを題材に、実際の AArch64 アセンブリを読み、色差成分のアップサンプリング処理を最適化し、NoCompiler を使って Lean 4 で機能的等価性を証明します。

## 1. NoCompiler を準備する

リポジトリのルートで以下のコマンドを実行します。Rust、Lean 4（Lake を含む）、AArch64 アセンブリに対応した Clang が必要です。[インストール手順](../README.md#1-install)も参照してください。

```sh
cargo build --release -p nocompiler-cli
export PATH="$PWD/target/release:$PATH"
(cd lean && lake build NoCompiler)
export GST_BENCH="$PWD/benchmarks/optimization/gstreamer"
```

ベンチマークには元のアセンブリ、最適化後のアセンブリ、証明用の certificate が収録されています。GStreamer 自体をビルドせずに演習を始められます。

## 2. 元のコードを理解する

`video_chroma_up_h2_u8` は AYUV 映像の 8 ビット色差成分を水平方向にアップサンプリングする関数です。NV12/YUY2 → RGB の変換経路で実行されます。ベンチマークの QEMU トレースでは、この処理で実行された translation block の約 7% を占めています。

[元のアセンブリ](../benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s)を開きます。

隣接する二つのサンプル `a` と `b` から、次の二つの補間値を計算します。

```text
left  = (3*a + b + 2) >> 2
right = (a + 3*b + 2) >> 2
```

コンパイラはシフト付き加算命令を使って 3 倍の計算を行います。以下は一つの色差チャンネルの演算部分です。実際のループでは二つのチャンネルの演算が交互に配置されています。

```asm
add w15, w11, w11, lsl #1
add w0, w14, w14, lsl #1
add w15, w15, w14
add w15, w15, #2
add w11, w11, w0
add w11, w11, #2
lsr w15, w15, #2
lsr w11, w11, #2
```

## 3. 最適化候補を書く

二つの式には共通する `a + b + 2` が含まれています。一度求めて再利用します。

```text
t     = a + b + 2
left  = (t + 2*a) >> 2
right = (t + 2*b) >> 2
```

AArch64 のシフト付き `add` 命令を使えば、レジスタの値の 2 倍を一命令で加算できます。

```asm
add w15, w11, w14
add w15, w15, #2
add w3, w15, w11, lsl #1
add w15, w15, w14, lsl #1
lsr w3, w3, #2
lsr w15, w15, #2
```

これにより、チャンネルごとの演算命令を 8 命令から 6 命令に削減できます。[最適化候補全体](../benchmarks/optimization/gstreamer/candidates/video_chroma_up_h2_u8_share.s)では、ループ構造、メモリアクセス、アドレス計算を維持しています。ループ終了後には元の `x0` の値も復元します。

```sh
diff -u "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
        "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s"
```

## 4. 変換の等価性を証明する

ループを扱う場合、NoCompiler の path checker は、ループ先頭で二つの機械状態がどう対応するかを記述した relational certificate を利用できます。[chroma_up_h2_u8.rel](../benchmarks/optimization/gstreamer/certs/chroma_up_h2_u8.rel)を開きます。

この certificate は、オフセット `0x1c` にある二つのループ先頭を対応づけています。例えば次のように記述されています。

```text
cut L video_chroma_up_h2_u8+0x1c R video_chroma_up_h2_u8+0x1c
  vars j n m a b
  L x1 = x1
  R x1 = x1
  L x9 = j
  R x9 = j
```

`L` は元のコード、`R` は最適化候補を表します。両者の `x9` は同じシンボリックなインデックス `j` を持ちます。certificate 全体では、ループをまたいで必要な他のレジスタも対応づけ、ループ先頭で一致する必要がない一時レジスタを `free` と指定します。`zone 0` を指定しており、追加の入力事前条件はありません。

二つのアセンブリに対して証明を実行します。

```sh
nocompiler equiv prove \
  "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
  "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$GST_BENCH/certs/chroma_up_h2_u8.rel"
```

certificate は不変条件の候補を与えます。NoCompiler はループへの進入経路、対応する反復、終了経路を検査し、Lean の証明を生成します。`proved` と終了コード 0 を確認してください。得られる定理は、報告された観測条件の下での部分等価性です。両者の実行が終了するとき、観測対象となる結果とメモリが一致することを示します。証明の正確な保証範囲は、レポートの定理と仮定から確認できます。

## 5. 最適化の効果を評価する

ベンチマークでは LLVM 23 の `llvm-mca` を使ってループのスループットを推定しています。記録された結果は以下のとおりです。

| CPU | 指標 | 元のコード | 最適化後 |
| --- | --- | ---: | ---: |
| Cortex-A78AE | 反復あたりのサイクル数 | 8.01 | 7.51 |
| Cortex-A78AE | リソース制約による下限 | 7.8 | 7.0 |
| Neoverse-N1 | リソース制約による下限 | 11.7 | 10.3 |

数値はループ一反復あたりのサイクル数の静的推定値です。Cortex-A78AE ではリソース制約による下限が約 10% 減少しています。ループの抽出方法と LLVM のオプションは[計測スクリプト](../benchmarks/optimization/gstreamer/scripts/mca.py)を参照してください。同スクリプトの LLVM のパスは計測環境に依存しています。

## 6. 共有ライブラリへの適用

元のベンチマークでは実際にリンクされた AArch64 共有ライブラリについても等価性を証明し、L2 の `RelCheck.deployed_equiv` と `RelCheck.in_place` を得ています。これらの定理は、検査対象のコードを ELF ファイルと結びつけ、報告されたロード条件の下で指定領域外のロードイメージが変化していないことを示します。ベンチマークでは元のライブラリと最適化後のライブラリの出力ハッシュが一致し、GStreamer の映像テストも 67 件すべてに成功しています。

[GStreamer ベンチマークレポート](../benchmarks/optimization/gstreamer/README.md)には、バージョンを固定したビルド、共有ライブラリでの証明結果と仮定、差分テストについて記載されています。ここまでのアセンブリ演習はそのビルドなしで進められます。

## 参考資料

- [等価性証明 CLI リファレンス](../docs/reference/cli.md#8-equivalence-equiv-prove-options)
- [等価性の仕様](../docs/specification/equivalence.md)
- [信頼モデル](../docs/trust.md)
- [GStreamer 最適化ベンチマーク](../benchmarks/optimization/gstreamer/README.md)
