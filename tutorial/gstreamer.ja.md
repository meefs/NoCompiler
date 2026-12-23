# チュートリアル 1：NoCompiler で GStreamer を最適化する

GStreamer の映像ライブラリを題材に、AI コーディングエージェントに AArch64 のコンパイラ生成コードの最適化を依頼します。提案された候補を確認し、NoCompiler を使って Lean 4 で機能的等価性を証明します。

GStreamer は音声や映像を処理するライブラリです。映像変換の関数は一つのフレームの中でも何度も実行されるため、小さな最適化でも効果が期待できます。

通常、コンパイラはソースコードを CPU が実行する機械命令に変換します。アセンブリはその命令を人が読める形にしたものです。NoCompiler を使うと、AI が機械命令を直接最適化し、その結果の正しさを形式的に証明できます。アセンブリや Lean の知識がなくても、この演習を進められます。

必要なのはターミナル、Git、ローカルファイルの読み書きとコマンド実行ができる AI コーディングエージェントです。AI に最適化候補と証明用の certificate を用意してもらい、証明結果を確認するところまで進めましょう。

## 1. NoCompiler を準備する

公式インストーラーを使って NoCompiler をインストールします。CLI と Lean 4 プロジェクトがセットアップされます。また、AArch64 アセンブリに対応した Clang と `ld.lld` が PATH に必要です。

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

インストーラーから PATH の設定が案内された場合は、その指示に従ってください。他のインストール方法は [README のインストール手順](../README.md#1-install)を参照してください。

ベンチマークは NoCompiler のリポジトリに含まれています。以下のコマンドでリポジトリを取得し、そのディレクトリに移動します。

```sh
git clone https://github.com/nocompiler-dev/NoCompiler.git
cd NoCompiler
export GST_BENCH="$PWD/benchmarks/optimization/gstreamer"
nocompiler --version
```

ベンチマークには元のアセンブリ、最適化後のアセンブリ、証明用の certificate が収録されています。GStreamer 自体をビルドせずに演習を始められます。すでにリポジトリがある場合は、そのルートに移動して `GST_BENCH` を設定してください。以降のコマンドもこのターミナルで実行します。

元のファイルが存在することを確認しましょう。

```sh
ls "$GST_BENCH/orig/video_chroma_up_h2_u8.s"
```

拡張子 `.s` はアセンブリのファイルを表します。

## 2. AI に GStreamer の最適化を依頼する

映像データでは、明るさの情報よりも色の情報を低い解像度で持つことがあります。このような映像を RGB に変換する際には、隣り合う色の値から間の値を補う必要があります。今回は、その補間処理を担当する関数の一つ `video_chroma_up_h2_u8` を AArch64（64 ビット Arm の命令セット）で最適化します。

ベンチマークでは NV12 や YUY2 の映像を RGB に変換する際に頻繁にこの関数が実行されることが分かっています。

NoCompiler のディレクトリで、普段使っている AI コーディングエージェントを起動します。例えば Codex をインストール済みなら、以下のコマンドで起動できます。

```sh
codex
```

AI に次のプロンプトを貼り付けてみましょう。アセンブリファイルの操作や NoCompiler の実行も AI に任せます。

> NoCompiler を使って、`benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s` の AArch64 関数 `video_chroma_up_h2_u8` を最適化してください。ループ一反復あたりの実行命令数を削減できる箇所を探し、元のメモリ動作を保ち、156 バイト以内に収まるように独自の候補を `chroma-candidate.s` に書いてください。`nocompiler equiv prove` を使って機能的等価性を証明し、まず certificate の自動推論を試してください。推論だけでは難しい場合は、あなた自身で relational certificate を `chroma-candidate.rel` として作成し、推論に成功した場合も可能なら certificate を保存してください。NoCompiler で検査し、必要に応じて修正してください。証明レポートを保存し、証明できたかどうかを教えてください。元のファイルはそのままにし、入力事前条件は追加しないでください。証明結果とその仮定、可能であれば llvm-mca による性能改善の推定値を報告してください。証明オプションについては `docs/reference/cli.md` を参照してください。

AI の処理を待ちましょう。AI は元のアセンブリを分析し、最適化候補と certificate を準備し、NoCompiler を実行して証明結果に応じて修正できます。certificate とは、二つのプログラムが同じように動く理由を示すヒントをまとめた小さなファイルです。特にループの各反復の先頭で何が一致するかを記述します。NoCompiler はこのヒントを自動推論でき、難しい場合は AI が作成・修正します。Lean の証明や certificate を手で書く必要はありません。

モデルによって異なる最適化が見つかるかもしれません。以降では、AI の結果と比較できるよう、既存のベンチマークに収録された候補を解説します。

## 3. 提案された最適化候補を見てみる

ここでは GStreamer ベンチマークに収録されている候補を一例として紹介します。[元のアセンブリ](../benchmarks/optimization/gstreamer/orig/video_chroma_up_h2_u8.s)を開いて、どのような最適化ができるか見てみましょう。

隣接する二つの色の値 `a` と `b` から、重み付き平均を二つ計算します。`>> 2` は整数を右に 2 ビットシフトする記号で、ここでは 4 で割ることを意味します。`+ 2` は丸めのための加算です。

```text
left  = (3*a + b + 2) >> 2
right = (a + 3*b + 2) >> 2
```

例えば `a = 20`、`b = 40` なら、結果は 25 と 35 です。コンパイラはシフト付き加算命令を使って 3 倍の計算を行います。`w11` や `w14` はレジスタ（CPU 内部の小さな記憶領域）です。`add` は加算、`lsl` は左シフト、`lsr` は右シフトを行います。以下は一つの色差チャンネルの演算部分です。実際のループでは二つのチャンネルの演算が交互に配置されています。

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

同じ入力なら `t = 62` となり、結果はやはり 25 と 35 になります。AArch64 のシフト付き `add` 命令を使えば、レジスタの値の 2 倍を一命令で加算できます。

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

いくつかの入力で結果を比較すると最適化の仕組みを理解できます。ただし、ここで目指すのは定理の対象となるすべての入力についての保証です。NoCompiler は数学的な証明を検証するシステムである Lean 4 を用いて証明を生成します。

AI は最適化候補と relational certificate の両方を準備します（NoCompiler が推論した certificate も利用できます）。certificate には実行中に二つのプログラムのどの部分が一致すべきかが記述されます。NoCompiler はその主張を検査してから証明を生成します。certificate に誤りがあれば、検査結果をもとに AI が修正できます。

内容に興味がある場合は、[chroma_up_h2_u8.rel](../benchmarks/optimization/gstreamer/certs/chroma_up_h2_u8.rel)を開いてみましょう。以下の内部の説明は、演習を実行するうえでは読み飛ばしても構いません。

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

AI に、生成した候補と certificate を使って証明を実行してもらいましょう。AI の結果と比較したい場合は、最初のターミナルで以下のコマンドを実行し、ベンチマークに収録されている候補と certificate で証明を再現できます。

```sh
nocompiler equiv prove \
  "$GST_BENCH/orig/video_chroma_up_h2_u8.s" \
  "$GST_BENCH/candidates/video_chroma_up_h2_u8_share.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$GST_BENCH/certs/chroma_up_h2_u8.rel"
```

最初の二つのパスは元のアセンブリと最適化後のアセンブリを指定します。`--target aarch64` は命令セット、`--strategy path` はループに対応する checker を指定し、`--cert` は準備された certificate を渡します。NoCompiler はループへの進入経路、対応する反復、終了経路を検査し、Lean の証明を生成します。レポートのステータスが `proved` であることと、終了コードが 0 であることを確認してください。終了コードは直後に `echo $?` を実行すると確認できます。`unknown` などの失敗ステータスの場合、証明はまだ成立していません。得られる定理は、報告された観測条件の下での部分等価性です。両者の実行が終了するとき、観測対象となる結果とメモリが一致することを示します。証明の正確な保証範囲は、レポートの定理と仮定から確認できます。証明に失敗した場合は、checker の出力を AI に渡して、候補や certificate を修正し、再度証明するよう依頼してみましょう。

## 5. 最適化の効果を評価する

証明で正しさを確認したら、AI に元のコードと候補の性能を比較してもらいましょう。ベンチマークでは LLVM 23 の `llvm-mca` を使って、命令の実行に必要な CPU のクロックサイクル数を推定しています。記録された結果は以下のとおりです。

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
