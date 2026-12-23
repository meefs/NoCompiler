# チュートリアル 1：NoCompiler で GStreamer を最適化する

GStreamer の映像ライブラリを題材に、AI コーディングエージェントに AArch64 のコンパイラ生成コードの最適化を依頼します。提案された候補を確認し、NoCompiler を使って Lean 4 で機能的等価性を証明します。

## 1. NoCompiler を準備する

公式インストーラーを使って NoCompiler をインストールします。CLI と Lean 4 プロジェクトがセットアップされます。また、AArch64 アセンブリに対応した Clang と `ld.lld` が PATH に必要です。

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

インストーラーから PATH の設定が案内された場合は、その指示に従ってください。他のインストール方法は [README のインストール手順](../README.md#1-install)を参照してください。

NoCompiler のリポジトリをチェックアウトし、そのルートでベンチマークのパスを設定します。

```sh
export GST_BENCH="$PWD/benchmarks/optimization/gstreamer"
```

ベンチマークには元のアセンブリ、最適化後のアセンブリ、証明用の certificate が収録されています。GStreamer 自体をビルドせずに演習を始められます。

## 2. AI に GStreamer の最適化を依頼する

`video_chroma_up_h2_u8` は AYUV 映像の 8 ビット色差成分を水平方向にアップサンプリングする関数です。NV12/YUY2 → RGB の変換経路で実行されます。ベンチマークの QEMU トレースでは、この処理で実行された translation block の約 7% を占めています。

NoCompiler のリポジトリで普段使っている AI コーディングエージェントを起動し、例えば次のように依頼してみましょう。

> NoCompiler を使って、`benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s` の AArch64 関数 `video_chroma_up_h2_u8` を最適化してください。ループ一反復あたりの実行命令数を削減できる箇所を探し、元のメモリ動作を保ち、156 バイト以内に収まるように独自の候補を `chroma-candidate.s` に書いてください。`nocompiler equiv prove` を使って機能的等価性を証明し、必要に応じて relational certificate を作成してください。元のファイルはそのままにし、入力事前条件は追加しないでください。証明結果とその仮定、可能であれば llvm-mca による性能改善の推定値を報告してください。証明オプションについては `docs/reference/cli.md` を参照してください。

AI は元のアセンブリを分析し、最適化候補を提案して、NoCompiler を実行できます。証明結果に応じて候補を修正することもできます。好きなモデルで試してみましょう。モデルによって異なる最適化が見つかるかもしれません。

## 3. 提案された最適化候補を見てみる

ここでは GStreamer ベンチマークに収録されている候補を一例として紹介します。[元のアセンブリ](../benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s)を開いて、どのような最適化ができるか見てみましょう。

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

この例で提案された最適化は、二つの式に共通する `a + b + 2` を一度求めて再利用するものです。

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

AI に、生成した候補と certificate を使って証明を実行してもらいましょう。ベンチマークの候補については、次のコマンドでも証明を再現できます。

```sh
nocompiler equiv prove \
  "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
  "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$GST_BENCH/certs/chroma_up_h2_u8.rel"
```

certificate は不変条件の候補を与えます。NoCompiler はループへの進入経路、対応する反復、終了経路を検査し、Lean の証明を生成します。`proved` と終了コード 0 を確認してください。得られる定理は、報告された観測条件の下での部分等価性です。両者の実行が終了するとき、観測対象となる結果とメモリが一致することを示します。証明の正確な保証範囲は、レポートの定理と仮定から確認できます。証明に失敗した場合は、checker の出力を AI に渡して、候補や certificate を修正し、再度証明するよう依頼してみましょう。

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
