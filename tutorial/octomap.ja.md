# チュートリアル 2：OctoMap で自動証明と手書き証明を組み合わせる

[チュートリアル 1](gstreamer.ja.md) では、AI に GStreamer の最適化を依頼し、NoCompiler で等価性を証明しました。正しい最適化でも、自動検査だけでは証明できない数学的な条件が残ることがあります。今回は、その条件を証明する Lean 4 のコードも AI に書いてもらい、NoCompiler の自動証明と組み合わせます。

題材は、ロボットなどが三次元空間を把握するために利用する地図ライブラリ OctoMap です。空間を立方体に分割し、それぞれが最大 8 個の小さな立方体（子ノード）を持つ構造を使います。色付きの地図を作る場合、子ノードの平均色を求める必要があります。この役割を担う AArch64 関数 `ColorOcTreeNode::getAverageChildColor` を最適化します。

アセンブリや Lean の知識がなくても演習を進められます。実際のライブラリから抽出したアセンブリがベンチマークに収録されています。

## 1. ツールとサンプルを準備する

チュートリアル 1 を実施済みなら、同じ NoCompiler とリポジトリを利用できます。まだの場合は、公式インストーラーを使ってインストールしてください。

```sh
curl -fsSL https://nocompiler.dev/install.sh | sh
```

インストーラーから PATH の設定が案内された場合は、その指示に従ってください。Git、AArch64 アセンブリに対応した Clang、`ld.lld`、コマンド実行ができる AI コーディングエージェントも必要です。

リポジトリを取得します。すでに取得済みの場合はそのディレクトリに移動してください。

```sh
git clone https://github.com/nocompiler-dev/NoCompiler.git
cd NoCompiler
```

リポジトリのルートで以下のコマンドを実行します。

```sh
export OCTO_BENCH="$PWD/benchmarks/optimization/octomap"
nocompiler --version
ls "$OCTO_BENCH/orig/getAverageChildColor.s"
```

この `.s` ファイルには、コンパイラが生成した関数のアセンブリが入っています。この演習では OctoMap 自体をビルドしなくても進められます。

## 2. AI に平均色計算の最適化を依頼する

色は赤・緑・青（RGB）の三つの成分で表され、それぞれ 0 から 255 の値を持ちます。OctoMap では色が設定された子ノードについて、成分ごとに合計し、その子ノードの個数 `c` で割ります。例えば `(10, 20, 30)`、`(20, 30, 40)`、`(30, 40, 50)` の平均色は `(20, 30, 40)` です。

元のアセンブリでは整数の除算命令が 3 回実行されます。除算は CPU にとって比較的時間のかかる処理であり、3 回とも同じ値で割っています。計算を共通化できないか AI に考えてもらいましょう。

NoCompiler のディレクトリで AI エージェントを起動します。例えば Codex がインストールされている場合は `codex` と実行し、次のプロンプトを貼り付けます。

> NoCompiler を使って `benchmarks/optimization/octomap/orig/getAverageChildColor.s` を AArch64 向けに最適化してください。平均 RGB 色を求める計算を高速化できる箇所を探し、色の設定された子ノードがない場合も含めて元の関数の動作を維持してください。独自のアセンブリ候補を書き、二つの実行の対応関係を記述する relational certificate を自動推論または自らの記述によって準備してください。`nocompiler equiv prove` で等価性を証明してください。自動検査で未解決の数学的な条件が残った場合は、その証明課題を出力し、分かりやすく説明した上で Lean 4 の証明を書き、`--lemmas` で渡してください。元ファイルを維持し、入力事前条件は追加せず、最終的な証明結果と保証範囲、仮定、可能であれば性能推定値を報告してください。手順は `docs/reference/cli.md` と `docs/implementation/relational-checker.md` を参照してください。

AI はアセンブリ、certificate、Lean の証明ファイルを準備し、NoCompiler を実行して結果に応じて修正できます。以降では、AI が見つけた候補との比較用に、既存の OctoMap ベンチマークの候補を再現します。

## 3. 最適化候補を理解する

ベンチマークの[元のアセンブリ](../benchmarks/optimization/octomap/orig/getAverageChildColor.s)では、計算の最後に三つの除算を実行しています。`w9`、`w8`、`w10` は赤・緑・青の合計、`w11` は個数 `c` を格納するレジスタ（CPU 内部の小さな記憶領域）です。

```asm
udiv w9, w9, w11
udiv w12, w8, w11
udiv w8, w10, w11
```

`udiv` は符号なし整数の除算を行い、小数部分を切り捨てます。[最適化候補](../benchmarks/optimization/octomap/candidates/getAverageChildColor_v5.s)では、共通の乗数 `m` を一度求めてから、掛け算とビットシフトで各成分の平均を計算します。`floor` は小数部分の切り捨てを表します。

```text
m = floor((65535 + c) / c)
red   = floor((r * m) / 65536)
green = floor((g * m) / 65536)
blue  = floor((b * m) / 65536)
```

例えば `c = 3`、`r = 61` なら、通常の整数除算の結果は 20 です。乗数は 21846 となり、`floor(61 * 21846 / 65536)` も 20 になります。アセンブリでは `lsr #16` が非負の整数を 65536 で割り、余りを切り捨てる処理に相当します。

```asm
mov w14, #65535
add w14, w14, w11
udiv w14, w14, w11
mul w9, w9, w14
mul w12, w8, w14
mul w8, w10, w14
lsr w9, w9, #16
lsr w12, w12, #16
lsr w8, w8, #16
```

これで除算が 3 回から 1 回になります。この計算は、候補が利用する `1 <= c <= 8` かつ各符号なし合計値が 8192 未満という範囲で正確です。通常の利用では合計値は最大でも `8 * 255 = 2040` です。候補では高速な計算を使う前にこの範囲を実際にチェックし、範囲外なら元の三つの除算を実行します。色の設定された子ノードが 0 個の場合も別の経路で処理します。このチェックにより、入力事前条件を追加せずに等価性を証明できます。候補全体では子ノードのチェックも簡略化しており、元の 608 バイトの関数領域に収まります。

## 4. 手書き証明が必要な条件を見つける

NoCompiler の relational certificate は、二つの関数の実行途中の対応する地点でどの値が一致すべきかを記述した証明用のヒントです。ベンチマークには準備済みの[certificate](../benchmarks/optimization/octomap/certs/getAverageChildColor_v5.cert)があり、子ノードのチェックの間で途中の合計値と個数を対応づけています。

まず、この certificate を使い、Lean の補題を追加せずに証明を実行してみましょう。

```sh
nocompiler equiv prove \
  "$OCTO_BENCH/orig/getAverageChildColor.s" \
  "$OCTO_BENCH/candidates/getAverageChildColor_v5.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$OCTO_BENCH/certs/getAverageChildColor_v5.cert" \
  --goal-secs 60 --goal-rounds 1 --keep octomap-open-proof
```

`--goal-secs` は条件を手書き証明の課題として出力するまで自動検査で解決を試みる時間を指定します。`--goal-rounds` はその条件を仮に成立するとして他の検査を続ける回数、`--keep` は生成されたファイルの保存先です。ベンチマークの記録では、一つの条件が未解決になりました。生成された `goals.lem` を探してみましょう（`find octomap-open-proof -name goals.lem` で検索できます）。NoCompiler のバージョンや証明探索によっては、さらに自動で解決できる場合もあります。

未解決の条件とは、まだ数学的に証明する必要がある主張です。今回は、候補が高速な計算経路を通った場合に、元の関数と同じ RGB の値を返すという主張です。その中心にある数学的な等式は次のとおりです。

```text
floor(x / c) = floor(x * floor((65535 + c) / c) / 65536)
```

対象となる範囲は `1 <= c <= 8` かつ `0 <= x < 8192` です。実際の証明課題には、機械命令の整数演算や RGB の三つの結果を一つの戻り値にまとめる処理も反映されています。最終的な等価性の定理を得るには、この未解決の条件を証明する必要があります。

## 5. AI に Lean の証明を書いてもらう

Lean 4 は数学的な証明を記述・検証するための言語とシステムです。手書き証明とは、特定の主張のために明示的に用意する証明コードを指します。この部分も AI に書いてもらえます。例えば次のように依頼しましょう。

> `octomap-open-proof` に出力された未解決の証明課題を読み、平易な言葉で説明してください。生成された課題そのものを証明する Lean 4 の定理を書いてください。高速経路の条件から除数が 1〜8 のどれかであることを導き、8 通りに場合分けしてください。固定ビット幅の整数演算の各場合は Lean の `bv_decide` tactic で証明を試してください。`sorry` や追加の仮定を使わず、定理を参照する `.lem` ファイルを作成し、`--lemmas` で等価性の証明を再実行してください。証明を成立させるか、解決できない場合は具体的な原因を報告してください。

ベンチマークには、完成した証明が [ColorDivNormalized.lean](../benchmarks/optimization/octomap/lean/ColorDivNormalized.lean) に収録されています。定理の名前は `colour_div` です。まず候補の実際の分岐条件から値の範囲を導き、次に除数の 8 通りの場合に分けています。最後は `bv_decide` という Lean の tactic（証明を組み立てる機能）を利用しています。これは CPU の整数レジスタのようにビット幅が固定された整数（ビットベクトル）について、オーバーフローなども含めた等式を証明できます。

[colour_v5_normalized.lem](../benchmarks/optimization/octomap/lean/colour_v5_normalized.lem) は、生成された証明課題そのものを記述し、その課題を証明する Lean の定理を次の行で指定します。

```text
(proof lean ColorDivNormalized.lean colour_div)
```

`.rel` や `.cert` の certificate は二つの実行の途中の対応関係を記述します。`.lem` は未解決の証明課題と、それを証明する Lean の定理を結びつけます。NoCompiler は指定された定理がその課題を実際に証明していることを確認し、最終的な証明に利用します。

## 6. 自動証明と手書き証明を組み合わせる

ベンチマークの準備済み certificate と Lean の補題を使い、次のコマンドで証明を再現できます。

```sh
nocompiler equiv prove \
  "$OCTO_BENCH/orig/getAverageChildColor.s" \
  "$OCTO_BENCH/candidates/getAverageChildColor_v5.s" \
  --target aarch64 --strategy path --infer rust \
  --cert "$OCTO_BENCH/certs/getAverageChildColor_v5.cert" \
  --lemmas "$OCTO_BENCH/lean/colour_v5_normalized.lem" \
  --keep octomap-complete-proof
```

証明に成功した場合はレポートのステータスが `proved` になり、直後の `echo $?` が `0` を出力します。上記の簡略化された証明課題を使い、NoCompiler 0.1.6 で約 17 秒で証明に成功することを確認しました。以前のベンチマークの補題は、同じ等式を追加のビットマスクを含む記号式で記述しています。新しい checker で式の形が変わった場合には、AI に定理文を生成された課題に合わせてもらい、まず既存の証明本体をそのまま試してみましょう。この関数単位の等価性の定理は、追加の入力事前条件なしで、両方の実行が終了するときに観測対象の結果とメモリが一致することを保証します。デフォルトの native 証明モードでは、レポートに記載される `native_decide` と `bv_decide` に由来する補助公理が含まれます。詳しくは[信頼モデル](../docs/trust.md)を参照してください。

## 7. 最適化の効果を見る

ベンチマークでは LLVM 23 の `llvm-mca` を用い、Cortex-A78AE での関数呼び出し一回あたりの CPU クロックサイクル数を以下のように推定しています。

| 色付きの子ノード数 | 元のコード | 最適化後 |
| --- | ---: | ---: |
| 8 | 61 | 29 |
| 4 | 57 | 25 |

30 万件の差分テストでも元の関数と候補の結果が一致しています。OctoMap のテストでは元のビルドと最適化後のビルドがどちらも 17 件中 16 件に成功し、同じ `test_mapcollection` が両方で失敗しています。さらに、ベンチマークでは元の ELF 共有ライブラリと最適化後のライブラリがリンク時アドレスに配置する機械命令と証明対象を結びつける L2 の定理も、ロードに関する仮定の下で証明されています。ライブラリでの証明とビルドの詳細は [OctoMap ベンチマークレポート](../benchmarks/optimization/octomap/README.md#getaveragechildcolor)を参照してください。

この演習では、NoCompiler の自動検査で残った数学的な条件の証明を AI に用意してもらい、NoCompiler が残りを検証し、一つの等価性の定理に組み合わせる流れを体験しました。

## 参考資料

- [チュートリアル 1：GStreamer](gstreamer.ja.md)
- [OctoMap ベンチマーク](../benchmarks/optimization/octomap/README.md)
- [Relational checker の仕様](../docs/implementation/relational-checker.md)
- [等価性証明 CLI のオプション](../docs/reference/cli.md#8-equivalence-equiv-prove-options)
