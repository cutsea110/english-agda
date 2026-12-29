# english-agda

英語の例文を Agda の項として書き、構文ごとの制約と意味の違いを検証する小さな文法です。
Kim & Sells, *English Syntax: An Introduction*（2008）の第7章を参考に、
HPSG の主語要求の共有や結合価を、依存型のインデックスと再帰的な意味解釈で表しました。

## 最初の実験

「この問題はこの授業で言及するのが難しい」の *mention* を受動態にするとどうなるでしょうか。
次の3行は [テスト](test/Positive.agda) と [非文の例](test/negative/ToughPassive.agda) から抜き出したものです。

```agda
degree-passive = this-problem is-too-difficult-to be-mentioned in-this-class
bad            = this-problem is-difficult-to be-mentioned in-this-class
tough-active   = this-problem is-difficult-to mention-gap in-this-class
```

1. *too difficult* は程度構文です。問題が「言及される」主体という読みを許します。
2. *difficult* の Tough 用法では、問題に対応する非主語の空所が必要です。受動形の *be mentioned* にその空所がなく、Agda は `NonSubject closed` の証拠を見つけられません。
3. *mention* の目的語が空いているため、そこに問題を対応させられます。後置の `in-this-class` は空所の有無を変えません。

ここでの `-gap` は分析者が明示する空所です。Tough や Degree の例は構文木を直接書きます。
現在・肯定の基本的な平叙文は、[英文から構文木を探す](#英文から構文木を探す)こともできます。

## 実行方法

リポジトリのルートで実行します。ビルドは Agda の型検査です。

| コマンド | 内容 |
|---|---|
| `make` または `make build` | `test/Positive.agda` と依存するモジュールを `--safe` で型検査 |
| `make test` | ビルドと9件の失敗例の検査をまとめて実行 |
| `make clean` | `_build/` を削除し、全バージョンの Agda のビルドキャッシュを消去 |

Debian 13 では次のコマンドで準備できます。Agda 標準ライブラリは不要です。

```bash
sudo apt-get update
sudo apt-get install -y agda-bin make
```

`make test` は `bash scripts/test.sh` を実行します。
GitHub Actions でも Debian trixie の Agda 2.6.4.3 と公式バイナリの 2.9.0 で同じスクリプトを実行します。
各失敗例で終了コード 42、診断の発生元ファイル、失敗理由を照合します。
不一致の場合は両辺の順序と型を、インスタンス探索の失敗では要求された型を確認します。
Agda 2.9.0 ではエラー名も照合します。

個別に試す場合はプロジェクトのルートで実行します。最後のコマンドは意図的に失敗します。

```bash
agda --no-libraries --safe -i src -i test test/Positive.agda
agda --no-libraries --safe -i src -i test/negative test/negative/ToughPassive.agda
```

## 例文を追加する

次の内容を `test/Example.agda` に保存して
`agda --no-libraries --safe -i src -i test test/Example.agda` を実行します。

```agda
{-# OPTIONS --safe #-}
module Example where

open import English.DSL

example : Sentence
example = mary expects it to rain

reading : ∀ ρ → meaning ρ example ≡ orise expectV maryE raining
reading ρ = refl

acceptable : ∀ ρ → Literal ρ example
acceptable ρ = refl , tt
```

`ρ : Context` は人称代名詞の指示対象を与える関数です。この例の `it` は天候の形式主語なので、
どの `ρ` でも同じ意味になります。

`expects` を `persuades` に置き換えると、天候の *it* は説得の相手になれず、`Sentence` の構築に失敗します。
一方 `the-color-red tries-to be-his-favorite-color` は構築可能です。通常の読みでは「赤」に意識がないため、
`Literal` の証拠を作れません。この区別を統語上の * と意味上の # のモデルとして使います。

## 一つの構文木から英文と意味を得る

[Positive.agda](test/Positive.agda) では、同じ `reading-example` を使って英文、意味役割、文字どおりの読みを検査します。

```agda
open import English.DSL
open import English.Linearize

reading-example : Sentence
reading-example = john does (read-book this-book)

reading-text : linearize reading-example present-affirmative ≡ "John reads this book."
reading-text = refl

reading-roles : ∀ ρ → meaning ρ reading-example ≡ two readV johnE bookE
reading-roles ρ = refl

reading-literal : ∀ ρ → Literal ρ reading-example
reading-literal ρ = refl , refl
```

`does` は主語と述語を結ぶ `simple` の略記です。`present-affirmative` で現在・肯定の平叙文を指定すると、
動詞に三人称単数の語形 *reads* を使います。時制は今の意味表示には含めていません。

| 構文木 | 生成結果 | 確認できること |
|---|---|---|
| `mary does (examine pat)` | Mary examines Pat. | 他動詞の後に目的語を置く |
| `john does sleep` | John sleeps. | 目的語を取らず、`Literal` も成立する |
| `this-book does sleep` | This book sleeps. | 生成できるが、*sleep* が有生の主語を要求するため `Literal` は成立しない |
| `john seems-to leave` | 未対応 | `Sentence` と意味表示は作れるが、生成に必要な `DeclarativeForm` の証拠がない |

生成と解析の対象は、指示対象を持つ主語に `unary` または `transitive` を直接結合した文です。
固有名と普通名詞句は三人称単数とし、*this book* の限定詞も固定しています。
`unary` の *be careful* と *be his favorite color* は、主語に応じて *be* の部分だけを変えます。

## 英文から構文木を探す

Agda で [Positive.agda](test/Positive.agda) を開き、`parse "She examines him."` を正規化すると、
次の `recovered` の右辺が得られます。`analysis` は構文木と、その木から英文を生成するための証拠を持ちます。

```agda
open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse

she-examines : Sentence
she-examines = pro sheP does (examine (pro heP))

recovered : parse "She examines him." ≡ analyses (analysis she-examines present-affirmative ∷ [])
recovered = refl

roles : ∀ ρ → meaning ρ she-examines ≡ two examineV (ρ sheP) (ρ heP)
roles ρ = refl
```

生成と解析は同じ語形表を参照します。`pro heP` は主語なら *he*、目的語なら *him* になります。
動詞の現在形は主語の人称・数から選びます。次の `*` はこの断片で想定する読みでの不適格性を示し、入力には含めません。

| 入力 | 解析結果 |
|---|---|
| *She examines him.* / *I examine him.* / *They examine him.* | それぞれ元の構文木を1件復元 |
| *You examine him.* | 主語の単数・複数の2件 |
| `*They examines him.` / `*She examine him.` | 主語と動詞が一致せず `analyses []` |
| `*Her examines him.` / `*She examines he.` | それぞれ主格・目的格を満たさず `analyses []` |
| *This book sleeps.* | 解析は1件。文字どおりの読みは `Literal` が排除 |
| *She glorps him.* | 語彙にない最初の単語を `unknown-word "glorps"` として返す |

解析器は文頭の大文字、単語間の空白1個、末尾のピリオドを含めて生成時の表記を要求します。
候補がない場合だけ、大文字・小文字を区別せずに未知語を調べます。
`analyses []` はこの語彙と構文の範囲で候補がないことを表します。

指示対象は解釈時に `ρ : Pronoun → Entity` で与えます。例えば `ρ sheP = maryE`、`ρ heP = johnE` なら、
上の文の意味は `two examineV maryE johnE` です。*It sleeps.* の `pro itP` は天候の `it` と区別します。
この文の木は一つですが、`it` が鹿を指せば `Literal` が成立し、本を指せば成立しません。

この段階では *they* を複数として扱い、複数の指示対象も一つの `Entity` で代表させます。
同じ代名詞の出現ごとの指示の違いや束縛は未実装です。

## 主語要求と空所

`VP k g` の第1引数は主語要求、第2引数は残っている非主語の空所です。

| インデックス | 値 | 例 |
|---|---|---|
| `k : SubjectKind` | `referential`, `weather`, `existential` | `john`, 天候の `it`, 存在文の `there` |
| `g : Gap` | `closed`, `direct-object`, `prep-object` | `leave`, `mention-gap`, `sit-on-gap` |

`closed` でも主語はまだ必要です。主語と非主語の要求を別々に扱うことで、受動形に前置詞の目的語の空所が残る分析も試せます。
`hospital is-difficult-to be-admitted-to-gap` はこの断片が許す分析であり、話者間の容認度の差はモデル化していません。

| 構文 | Agda の例 | 上位の述語と項の関係 |
|---|---|---|
| Subject Raising | `it seems-to rain` | 下位 VP の主語要求をそのまま共有 |
| Subject Control | `john tries-to leave` | John は試みる者であり、去る者でもある |
| Object Raising | `mary believes there to be-a-problem` | there は下位 VP の要求を満たし、believe から独立の役割を受けない |
| Object Control | `mary persuades john to leave` | John は説得の相手であり、去る者でもある |
| Tough | `this-book is-hard-to (persuade john to read-gap)` | John が読む対象は this book |
| Degree | `this-problem is-too-difficult-to be-mentioned` | 主語読みと非主語空所読みを選べる |

`raise-s` は `VP k g → VP k g` の形で主語要求を引き継ぎます。
`raise-o` では目的語 `NP k` と下位の `VP k g` が同じ `k` を持ちます。
制御の場合は指示対象を持つ項を要求し、意味解釈で同じ個体を上位と下位の述語に渡します。
`fill-gap` は埋め込みを再帰的にたどり、残った空所を意味解釈のために埋めます。

## 何を証明しているか

`meaning` が構文木を記号的な命題に変換し、`Literal` がその語彙の選択制限を満たすかを表します。
`refl` は両辺を計算すると同じ項になることを示します。例えば歯科医が Pat を診察する文では、
能動・受動を入れ替えても *likely* の下で得られる命題は同じです。
*eager* の場合は希望する人物が変わり、両辺の等しさから矛盾を導けます。
[Positive.agda](test/Positive.agda) にはこの両方と、意味的に不自然な読みを排除する証明があります。

| ファイル | 担当 |
|---|---|
| [Features](src/English/Features.agda) | 主語の種類、空所、人称・数・格、代名詞、個体、意味素性 |
| [Lexicon](src/English/Lexicon.agda) | 語彙クラス、項ごとの役割と選択制限 |
| [Syntax](src/English/Syntax.agda) | VP の結合、空所の伝播、文の形成 |
| [Semantics](src/English/Semantics.agda) | 代名詞の解釈、引数の対応、態の正規化、選択制限の検査 |
| [Morphology](src/English/Morphology.agda) | 名詞句の表記、代名詞の格変化、主語に一致する現在形 |
| [Linearize](src/English/Linearize.agda) | 生成可能な構文の証拠、語順、文頭の大文字化と句点 |
| [Parse](src/English/Parse.agda) | 語形と語順に合う構文木の列挙、未知語の報告 |
| [DSL](src/English/DSL.agda) | 前置・中置・後置と mixfix 記法による例文の組み立て |

## 実装の範囲

- HPSG の素性構造の一部を型で近似しています。完全な単一化器、時制の切り替え、島の制約は未実装です。1つの VP が保持する非主語の空所は最大1個です。
- 意味表現は例文間の項の対応を比較するためのものです。暗黙の一般人と省略された動作主を暫定的に `personE` で代表させています。量化、モダリティの真理条件、程度の閾値は計算しません。
- 有生性などは小さな固定の語彙表で与えています。擬人化、比喩、語義や文脈による違いは今後の課題です。
- 証明の対象はこの断片に明記した仮定から導かれる性質です。自然言語としての容認度は例文と照らし合わせて改善していきます。
