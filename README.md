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

ここでの `-gap` は構文木に明示した空所です。[英文から構文木を探す](#英文から構文木を探す)ときは、
解析器が *mention* の後に目的語がないことを検出し、上位の述語がその空所を許すか調べます。

## 実行方法

リポジトリのルートで実行します。ビルドは Agda の型検査です。

| コマンド | 内容 |
|---|---|
| `make` または `make build` | `test/Positive.agda` と依存するモジュールを `--safe` で型検査 |
| `make test` | ビルドと26件の失敗例の検査をまとめて実行 |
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
動詞に三人称単数の語形 *reads* を使います。`meaning` は項の対応を、`interpret` は文の種類・時制・極性などを含む意味表示を返します。

| 構文木 | 生成結果 | 確認できること |
|---|---|---|
| `mary does (examine pat)` | Mary examines Pat. | 他動詞の後に目的語を置く |
| `john does sleep` | John sleeps. | 目的語を取らず、`Literal` も成立する |
| `this-book does sleep` | This book sleeps. | 生成できるが、*sleep* が有生の主語を要求するため `Literal` は成立しない |
| `john seems-to leave` | John seems to leave. | 主語と一致するのは *seems*。去る者は John |

## 名詞句と基本五文型

同じ `bookN` から `common thisD plain bookN` と `common theseD plain bookN` を作れます。
限定詞の型が名詞の可算性と名詞句の数を決めます。主語の数は動詞にも反映されます。

| 名詞句の構造 | 生成例 |
|---|---|
| `common thisD plain bookN` | This book is old. |
| `common theseD plain bookN` | These books are old. |
| `common theseD (modified oldA) personN` | These old people sleep. |
| `common aD (modified oldA) bookN` | John reads an old book. |
| `common aD (modified redA) appleN` | Mary eats a red apple. |
| `common everyD plain studentN` | Every student reads a book. |
| `common thisD plain waterN` | This water is red. |

`aD` は単数の可算名詞を要求します。*a* と *an* は直後の語に応じて選びます。
ここでは *water* を物質の意味に限定し、飲み物の注文で一杯を表す用法は扱いません。
[a water の構築](test/negative/IndefiniteMass.agda) は `mass` と `count` が一致せずに失敗します。
`everyD` も単数の可算名詞を要求します。[複数を指定する項](test/negative/EveryPlural.agda)は型検査に失敗し、
*Every students read a book.* と *Every water is red.* はどちらも解析候補が0件です。
形容詞は名詞の前に一つまで置けます。`meaning` は項の対応を比較するために主要部ごとに代表個体を使い、
[`scope`](#量化と作用域) は *every* と *a/an* の制限に名詞と形容詞の両方を使います。

| 文型 | 構文木 | 英文 |
|---|---|---|
| SV | `john does sleep` | John sleeps. |
| SVC | `these-books does (copular oldA)` | These books are old. |
| SVO | `john does (read-book this-book)` | John reads this book. |
| SVOO | `john does (double-object showV mary the-problem)` | John showed Mary the problem. |
| SVOC | `john does (object-predicate makeV mary happyA)` | John made Mary happy. |

SVC と SVOC の補語には形容詞を使います。*Mary is happy.* と *John made Mary happy.* のどちらでも、
*happy* が表す性質は Mary に帰属します。*John made this book happy.* も構築・解析できますが、
*happy* が感覚や意識を持つ対象を要求するため `Literal` は成立しません。
ここでの *make* は「〜をある状態にする」という語義です。製作を表す SVO はこの語彙に含めていません。

### show と explain の違い

```agda
open import English.DSL
open import English.Linearize

shown : Sentence
shown = john does (double-object showV mary the-problem)

text : linearize shown past-affirmative ≡ "John showed Mary the problem."
text = refl

same-roles : ∀ ρ → meaning ρ shown ≡ meaning ρ (john does (to-dative showV the-problem mary))
same-roles ρ = refl
```

この断片では *show* と *give* に `Transfer alternating` を与え、二重目的語と *to* を使う語順を認めます。
どちらの語順でも、意味表示では動作主・受け手・対象の順に引数を並べます。
*explain* は `Transfer to-only` とし、説明の相手を明示するときに *to* を要求します。

| 入力 | この断片での結果 |
|---|---|
| *John showed Mary the problem.* | `three showV johnE maryE problemE` |
| *John showed the problem to Mary.* | `three showV johnE maryE problemE` |
| *John explained the problem to Mary.* | `three explainV johnE maryE problemE` |
| `*John explained Mary the problem.` | 解析候補が0件。[構文木を直接作る試み](test/negative/ExplainDoubleObject.agda)も `DativeFrame` の不一致で失敗 |

この対比は現代標準英語の上記の語義について採用した仮定です。Agda では、この語彙指定から帰結する型の不一致と、有限の解析器が返す候補をそれぞれ検査しています。

## 定形節・助動詞・態

*John reads this book.* の主語と述語を保ったまま、`statement` と `question` で語順を切り替えられます。
`infl` の引数は順に時制、極性、法助動詞、相です。

```agda
open import English.DSL
open import English.Linearize

s : Sentence
s = john does (read-book this-book)

c : Clause s
c = clause (infl present positive no-modal simple-aspect)

plain-text : linearize s (statement c) ≡ "John reads this book."
plain-text = refl

question-text : linearize s (question c) ≡ "Does John read this book?"
question-text = refl

negative-text : linearize s (statement (clause (infl present negative no-modal simple-aspect)))
                ≡ "John does not read this book."
negative-text = refl
```

時制と主語との一致を示すのは先頭の動詞です。一般動詞だけの節を疑問文や否定文にすると *do* がこの役割を引き受けます。
コピュラの *be* や助動詞がある場合は、その動詞を使います。疑問文では定形だけが主語の前に出ます。

| 例 | 直後の動詞に要求する形 |
|---|---|
| Does John **read** this book? | *do* の後に原形 |
| Will these books **be** read? | 法助動詞の後に原形 |
| Has John **been** reading this book? | 完了の *have* の後に過去分詞 |
| He is **being** examined by her. | 進行の *be* の後に現在分詞 |
| Has this book been **read** by John? | 受動の *be* の後に過去分詞 |

[Clause](src/English/Clause.agda) の `chain` は法助動詞、完了、進行、受動の順に必要な要素を組み立てます。
`Auxiliary f g` は自分が取る語形 `f` と、後続の動詞に要求する語形 `g` を表します。
[定形を do に続ける例](test/negative/FiniteAfterDo.agda)と[現在分詞を完了の have に続ける例](test/negative/IngAfterPerfect.agda)は型検査に失敗します。
文字列の `Does John reads this book?` もすべての語が登録済みですが、解析候補は0件です。

`this-book does (passive-by readV john)` は *by John* を伴う受動文です。
同じ節の指定なら、動作主を明示した受動文と対応する能動文で `interpret` が一致することを
[passive-roles](test/Positive.agda) で任意の他動詞と項について証明しています。
動作主を省くと、意味解釈では従来通り `personE` を使います。

この断片は *can/could*、*will/would*、*may/might* をそれぞれ現在形と過去形の組として扱います。
時制・否定・法助動詞の作用域については[単文の解釈](#量化と作用域)で扱います。仮定の読みは未実装です。
完了・進行・受動を重ねた *might have been being read* のような形は語形の連鎖を検査する例です。
個々の述語が進行形で自然かどうかや、使用頻度は判定しません。

## 補文を選ぶ語彙

同じ「この本を読む」という内容でも、上位の語義に応じて補文の形が変わります。
[Lexicon](src/English/Lexicon.agda) の `ComplementPredicate` は、取れる補文の形を型に持ちます。

| 形 | この断片での語義 | 例 |
|---|---|---|
| `finite-that` | *think*, *say* | Mary thinks that John reads this book. |
| `to-infinitive` | *want*, *try*（試みる）, *eager*, *ready* | John wants to read this book. |
| `gerund` | *enjoy*, *try*（試しに行う） | John enjoys reading this book. |

*John tried to read this book.* と *John tried reading this book.* は別々の語義で解析できます。
*enjoy* には動名詞を取る語義を登録しました。`*John enjoys to read this book.` は解析候補が0件で、
[この語義に不定詞を与える項](test/negative/EnjoyInfinitive.agda)も型検査に失敗します。

`embed-that` はすでに作った `Clause` の主語・述語・時制などを使って、新しい VP を作ります。
主節を疑問文にしたときも、*that* 以下は平叙文の語順を保ちます。

```agda
open import English.DSL
open import English.Linearize

lower : Clause (pro heP does (read-book this-book))
lower = clause (infl past negative no-modal simple-aspect)

thought : Sentence
thought = pro sheP does (embed-that thinkV lower)

text : linearize thought (question (clause (infl present positive no-modal simple-aspect)))
       ≡ "Does she think that he did not read this book?"
text = refl
```

Raising と Control の不定詞は単純形・進行形・完了形・完了進行形を選べます。
動名詞は直上の述語と主語を共有する単純形・完了形を扱います。どちらでも下位に受動の VP を置けます。
例えば *Mary thinks that John enjoys reading this book.* で読むのは John です。

| VP | 生成例 |
|---|---|
| `raise-s-with seemV perfect leave` | John seems to have left. |
| `raise-s-with seemV perfect-progressive (read-book this-book)` | John seems to have been reading this book. |
| `gerund-clause enjoyV simple-ing (passive-by examineV mary)` | He enjoys being examined by Mary. |
| `gerund-clause enjoyV perfect-ing (passive thankV)` | Mary enjoyed having been thanked. |

ここでの *being examined* は受動の動名詞です。進行形の動名詞、独立した主語を伴う動名詞、
分詞による名詞修飾、*that* の省略は未実装です。補文の中の目的語も [wh 疑問文と関係節](#wh-疑問文と関係節) の空所にできます。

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
| *I read these books.* | 現在と過去の綴りが同じため2件 |
| `*They examines him.` / `*She examine him.` | 主語と動詞が一致せず `analyses []` |
| `*Her examines him.` / `*She examines he.` | それぞれ主格・目的格を満たさず `analyses []` |
| *This book sleeps.* | 解析は1件。文字どおりの読みは `Literal` が排除 |
| *She glorps him.* | 語彙にない最初の単語を `unknown-word "glorps"` として返す |

解析器は文頭の大文字、単語間の空白1個、末尾のピリオドまたは疑問符を含めて生成時の表記を要求します。
否定は短縮せず、平叙文で *can* と *not* が隣接するときは *cannot* と綴ります。
候補がない場合だけ、大文字・小文字を区別せずに未知語を調べます。
`analyses []` はこの語彙と構文の範囲で候補がないことを表します。
例えば *John enjoys reading.* は自然な英文ですが、ここでは *read* の自動詞用法が未登録なので候補がありません。
VP や名詞句の内部に再帰するときは、上位の述語や主要部を少なくとも1語消費しています。
そのため入力の語数から探索の深さの上限を決められます。

指示対象は解釈時に `ρ : Pronoun → Entity` で与えます。例えば `ρ sheP = maryE`、`ρ heP = johnE` なら、
上の文の意味は `two examineV maryE johnE` です。*It sleeps.* の `pro itP` は天候の `it` と区別します。
この文の木は一つですが、`it` が鹿を指せば `Literal` が成立し、本を指せば成立しません。

この段階では *they* を複数として扱い、複数の指示対象も一つの `Entity` で代表させます。
普通の代名詞は出現ごとに指示を変えられません。[再帰代名詞](#再帰代名詞の束縛)は局所的な主語に従います。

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

### Raising の下の Tough と Degree

`be-tough` と `be-degree` は VP を作ります。例えば次の木では、数の一致は主節の *Do* に現れ、
*these books* は下位の *read* の目的語として解釈されます。

```agda
open import English.DSL
open import English.Linearize

books : Sentence
books = these-books seems-to (be-tough easyA direct read-gap)

text : linearize books (question (clause (infl present positive no-modal simple-aspect)))
       ≡ "Do these books seem to be easy to read?"
text = refl

roles : ∀ ρ → meaning ρ books ≡ sr seemV (difficulty easyA (two readV personE bookE))
roles ρ = refl
```

| 入力 | この断片での結果 |
|---|---|
| *This book seems to be easy to read.* | 目的語の空所を *this book* に対応させる |
| `*This book seems to be easy to read it.` | *it* が目的語を満たすので Tough に必要な空所がない |
| *This problem seems to be too difficult to be mentioned.* | Degree では *this problem* が受動の下位主語になる |
| `*This problem seems to be difficult to be mentioned.` | Tough では受動の主語以外に空所が必要 |
| *The hospital is difficult to be admitted to.* | 受動でも前置詞 *to* の目的語が空いている |

意味解釈では、下位の主語と空所を埋める名詞句を別々に渡します。
[fill-meaning](src/English/Semantics.agda) は、先に `fill-gap` で空所を埋めてから解釈しても同じ結果になることを示します。
[tough-preserved と degree-preserved](test/Positive.agda) で、元の読みとの一致を任意の適格な引数について証明しました。
冒頭の *This problem is too difficult to be mentioned in this class.* では、
*in this class* が *be mentioned* に掛かる木と、*be too difficult …* 全体に掛かる木の両方が返ります。

## wh 疑問文と関係節

*Which book did Mary read?* と *the book that Mary read* では、どちらも Mary が読む対象が空いています。
[Syntax](src/English/Syntax.agda) の `Dependency` でこの部分を共有し、疑問文でだけ助動詞を主語の前に出します。

```agda
open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse

past-simple : Inflection
past-simple = infl past positive no-modal simple-aspect

mary-read : Dependency
mary-read = object-site direct mary read-gap

q : Sentence
q = wh (which singular plain bookN) mary-read

book : NP referential
book = relative theD plain bookN past-simple mary-read

question-text : linearize q (ask past-simple) ≡ "Which book did Mary read?"
question-text = refl

relative-text : np-form nominative book ≡ "the book that Mary read"
relative-text = refl

recovered : parse-np "the book that Mary read" ≡ book ∷ []
recovered = refl
```

関係節を扱えるように、`NP` の定義を `English.Syntax`、名詞句全体を生成する `np-form` を `English.Linearize` に移しました。
`parse` は文全体を、`parse-np` は文中の主格の表記を使った名詞句を解析します。
後者は句読点を付けずに入力し、候補のリストを返します。例えば *the book that I read* には現在形と過去形の2件が残ります。
未知語の診断は文全体の `parse` にあります。
関係節を持つ名詞句は *The book that Mary read is old.* の主語にも、*John reads the book that Mary read.* の目的語にもなります。

| 問う位置 | 疑問文 | 関係節を含む名詞句 | 制約 |
|---|---|---|---|
| 主語 | Who reads this book? | the person that reads this book | `subject-site` に主語だけを待つ VP を渡す。主語との一致を保つ |
| 直接目的語 | Which book did Mary read? | the book that Mary read | `object-site direct` に明示した主語と、直接目的語が空いた VP を渡す |
| 前置詞の目的語 | Which chair did Mary sit on? | the chair that Mary sat on | `object-site prep` では前置詞を残す |

主語を問う肯定文では倒置がなく、否定文では *Who does not read this book?* のように *do* が現れます。
`*Which book did Mary read it?` は *it* が空所を埋めているため候補がありません。
[その木を直接作る項](test/negative/WhResumptive.agda)も `closed` と `direct-object` が一致せず失敗します。

意味表示の `queried` は問う名詞句を、`restricted` は関係節の主要部・時制などの指定・条件・主節の命題を記録します。
例えば *John reads the book that Mary read.* では、Mary が読んだ対象も John が読む対象も `bookE` です。
代表個体は *who* で `personE`、*which* で主要部の名詞から決めます。疑問文や関係節では答えの集合や限定詞の作用域は計算しません。
*Which book sleeps?* と *The book that sleeps is old.* は構文を復元できますが、どちらも `Literal` が成立しません。

### 長距離依存と関係節の島

この断片では、補文内の非主語の空所を上位の述語に渡せます。
*Which book did John say that Mary read?* では、倒置は主節だけで起こり、*read* の主語は Mary のままです。
*Which book did Mary persuade John to read?* では、読むのは説得される John です。

関係節は内部で一つの依存を完結させ、外側に空所を渡さない「島」として扱います。
*John thanked the person that examined this book.* と *Which book did the person examine?* は往復できますが、
`*Which book did John thank the person that examined?` には候補がありません。
[主語関係節の中に別の空所を残す項](test/negative/RelativeEscape.agda)も型検査に失敗します。

これらはこの断片で採用した判断です。例えば *Which book did Mary enjoy reading?* は
*enjoy* が選ぶ動名詞補文を通る読みを許しています。動名詞句を名詞句として解釈する場合や、
関係節からの取り出しで話者・文脈によって容認度が揺れる場合は区別しません。
島一般の理論や、英語で可能な全分析を証明したわけではありません。

## 修飾と比較

### 同じ with 句の二つの読み

*I saw a man with a telescope.* を解析すると、次の2件が返ります。

| 係り先 | 読み | 意味表示の一部 |
|---|---|---|
| VP *saw a man* | 私が望遠鏡を使って男性を見た | `instrument telescopeE …` |
| NP *a man* | 私が望遠鏡を持っている男性を見た | `possession manE telescopeE …` |

```agda
open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse

tool-reading owner-reading : Sentence
tool-reading = pro iP does (with-instrument (transitive seeV (ref manE)) (ref telescopeE))
owner-reading = pro iP does (transitive seeV (with-noun aD plain manN (ref telescopeE)))

both : parse "I saw a man with a telescope." ≡ analyses
  (analysis tool-reading past-affirmative ∷ analysis owner-reading past-affirmative ∷ [])
both = refl
```

解析器は *a man* までで名詞句を閉じる候補と、*with* の後の目的格名詞句まで含める候補を残します。
*Mary examined the man with the computer.* でも同じ2通りを返します。
[Positive.agda](test/Positive.agda) の `distinct-attachments` は任意の文脈で二つの意味表示が異なることを示します。

この断片での *with* は動詞句に付くと道具、普通名詞に付くと所持を表すと仮定しました。
`Literal` は道具と所持品に物理的な対象、所持者に有生の対象を要求します。
同伴などの別の語義や、その道具が実際に役に立つかは判定しません。

### 副詞と形容詞の比較

| 構造 | 例 | 検査する制約 |
|---|---|---|
| `manner` | John reads this book carefully. | 様態の副詞を目的語の後に置く |
| `with-instrument` と `manner` | Which man did Mary examine carefully with a telescope? | 修飾語を重ねても *examine* の目的語の空所が残る |
| `compare-to greater` | John is older than Mary. / They were more careful than her. | 形容詞に応じて比較級を選び、*than* の後に目的格の名詞句を置く |
| `compare-to equal-degree` | John is as old as Mary. | *as* の間には原級を置く |

`*John is older as Mary.` は解析候補がありません。*Mary is happier than this book.* は解析できますが、
比較対象の両方に *happy* の選択制限を課すため `Literal` は成立しません。
副詞の位置は VP 末に限っています。比較節・最上級や、実際の年齢などの大小関係の計算は未実装です。

## 節の接続と省略

`linked` は二つの節を結びます。第1節を主節として、`connect` は第2節を後ろに置き、
`fronted` は従属節を前に置きます。どちらの語順でも、条件を表すのは *it rains* です。

```agda
open import English.DSL
open import English.Linearize

main-form : Inflection
main-form = infl present positive (with-modal willM) simple-aspect

condition : Sentence
condition = linked mary leave (subordinate ifC) it
  (infl present positive no-modal simple-aspect) rain

final-text : linearize condition (connect main-form) ≡ "Mary will leave if it rains."
final-text = refl

initial-text : linearize condition (fronted main-form) ≡ "If it rains, Mary will leave."
initial-text = refl
```

前置した従属節の後にはコンマと空白1個を置きます。従属接続詞は *if*, *because*, *when*、
等位接続詞は *and*, *or*, *but* を扱います。二つの定形節はそれぞれ主語と時制・極性・法助動詞・相を持ちます。
[等位節を前置する項](test/negative/FrontedCoordinate.agda)や
[従属節に未充足の目的語を残す項](test/negative/UnfilledAdjunct.agda)は型検査で失敗します。

| 形式 | 生成例 | 共有する情報 |
|---|---|---|
| `share-subject present` | John reads this book and sleeps. | どちらの動詞も John と一致する |
| `elide-vp present no-modal simple-aspect` | John reads this book and they do too. | *they* の後に *read this book* を復元する |
| `elide-vp present no-modal perfect` | They have left and Mary has too. | 完了の *have* を Mary に合わせて *has* にする |

省略した形とすべて発音する形は同じ構文木を使います。`elide-vp` の型は両節に同じ VP を要求するため、
[異なる VP を省略する項](test/negative/EllipsisMismatch.agda)を作れません。
*John sleeps and this book does too.* は構文を復元できますが、省略部分でも *sleep* は有生の主語を要求します。

対象は、平叙文の最上位での2節の接続です。主語共有は同じ単純現在・過去の肯定形、
VP 省略は時制・法助動詞・相を共有する肯定の *and … too* に限ります。
条件文では節の語順と独立した活用を検査します。反実仮想の読みや時制の組み合わせに関する制約は未実装です。

## 量化と作用域

*Every student read a book.* の解析候補は1件です。主語が単数なので、現在形なら *reads* になります。
この過去形の構文木から [English.Scope](src/English/Scope.agda) は二つの読みを作ります。

| 読み | 学生2人が別々の本を一冊ずつ読んだ | 学生2人が同じ一冊を読んだ |
|---|---|---|
| ∀学生 ∃本　各学生に読んだ本がある | 真 | 真 |
| ∃本 ∀学生　全員が読んだ本がある | 偽 | 真 |

最初の読みでは同じ本を選んでも構いません。[Positive.Classroom](test/Positive.agda) では学生2人と本2冊を
含むモデルを作り、`true-in` でこの表の4通りを検査しています。

```agda
open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse
open import English.Scope

s : Sentence
s = common everyD plain studentN does (read-book (common aD plain bookN))

one-tree : parse "Every student read a book." ≡ analyses (analysis s past-affirmative ∷ [])
one-tree = refl

two-readings : ∀ ρ → scope ρ s past-affirmative ≡ readings
  (tensed past (quantify (every plain studentN)
     (quantify (some plain bookN) (pred₂ readV (bound (up here)) (bound here)))) ∷
   tensed past (quantify (some plain bookN)
     (quantify (every plain studentN) (pred₂ readV (bound here) (bound (up here))))) ∷ [])
two-readings ρ = refl
```

解析候補 `a : Analysis` からは `scope-of ρ a` を使えます。`here` は一番内側の量化子、
`up here` は一つ外の量化子を指します。順序を入れ替えても `readV` の第1引数は学生、第2引数は本です。
`Formula n` の `n` は参照できる変数の数です。結果は閉じた `Formula 0` なので、
[束縛先のない変数](test/negative/FreeVariable.agda)は使えません。

### 否定と法助動詞

| 例 | 量化子が外側 | 否定や法助動詞が外側 |
|---|---|---|
| Every student did not leave. | 一人も去らなかった | 全員が去ったわけではない |
| Every student can leave. | 各人に去れる状況がある | 全員が去れる状況がある |

この断片では両方を候補にします。実際にどの読みが自然かは文脈や強勢にもよります。
時制は一番外側、相は述語のすぐ外側に固定します。否定と法助動詞が共起するときはまとめて扱い、
*cannot* は「可能」の外に否定、*will not* と *may not* は法助動詞の内側に否定を置きます。
量化子が二つならその前・間・後にこのまとまりを置きます。隣接する全称同士や存在同士は順序を一つにまとめます。
時制・様相・相の具体的な解釈は `Model` で指定します。テストでは *can* を二つの状況のうち少なくとも一方で
成り立つこととし、各状況で一人ずつしか去れない場合に上の二つの読みの真偽が分かれることを確認します。

`scope` の対象は、指示的な主語を取る単文の平叙文のうち、SV、形容詞の SVC、SVO、再帰形、
動作主を示す *by* 付き受動文です。名詞句は *every* と *a/an* による量化、固有名などの固定表現、
普通の代名詞、無修飾の単数の *this/the* を扱います。最後の二つの限定詞には主要部の代表個体を使います。
関係節や補文を含む文などには `outside-fragment` を返します。これは作用域の計算範囲を示します。
構文の成否は `parse` で、*Every book sleeps.* のような選択制限の違反は `Literal` で確認できます。

## 再帰代名詞の束縛

`reflexive examineV` は主語と直接目的語に同じ項を使う VP です。
*Every student examines themselves.* では一つの量化子の下で `pred₂ examineV (bound here) (bound here)` を作ります。
普通の代名詞を使った *Every student examines him.* では目的語が文脈 `ρ heP` で決まります。

| 解析できる文 | 形を変えたときの結果 |
|---|---|
| John examines himself. | *John examines herself.* はこの語彙で候補0件 |
| You examine yourself. | *You examine yourselves.* なら主語は複数 |
| John persuades Mary to examine herself. | *himself* に替えると、不定詞の主語に合わず候補0件 |
| John thinks that Mary examines herself. | *himself* に替えると、that 節の主語に合わず候補0件 |

語彙上の仮定として John と Ben に *himself*、Mary に *herself*、Pat や *student* には単数でも
*themselves* を使います。*John examines himself and Mary does too.* は省略部分の主語に合わせ、
Mary が自分を診察する読みを与えます。対応するのは他動詞の直接目的語の再帰形です。
強調用法、長距離の照応、普通の代名詞に対する同一指示の制限は扱いません。

## 何を証明しているか

`meaning` が構文木を記号的な命題に変換し、`Literal` がその語彙の選択制限を満たすかを表します。
`refl` は両辺を計算すると同じ項になることを示します。例えば歯科医が Pat を診察する文では、
能動・受動を入れ替えても *likely* の下で得られる命題は同じです。
*eager* の場合は希望する人物が変わり、両辺の等しさから矛盾を導けます。
[Positive.agda](test/Positive.agda) にはこの両方と、意味的に不自然な読みを排除する証明があります。

| ファイル | 担当 |
|---|---|
| [Features](src/English/Features.agda) | 主語の種類、空所、人称・数・格、時制・極性・法助動詞・相、可算性、個体、意味素性 |
| [Nominal](src/English/Nominal.agda) | 名詞句の構造、限定詞と名詞の組み合わせ、形容詞・前置詞句・関係節による修飾 |
| [Lexicon](src/English/Lexicon.agda) | 語彙クラス、項ごとの役割と選択制限 |
| [Syntax](src/English/Syntax.agda) | VP の結合、空所の伝播、wh 疑問文・関係節に共通する依存、文の形成 |
| [Semantics](src/English/Semantics.agda) | 代名詞の解釈、引数の対応、態の正規化、選択制限の検査 |
| [Scope](src/English/Scope.agda) | 束縛変数、量化と作用域の候補、有限モデルでの真偽の評価 |
| [Clause](src/English/Clause.agda) | 定形節、文の種類、節の前置と省略の条件、定形・非定形で共有する助動詞の順序と語形の要求 |
| [Morphology](src/English/Morphology.agda) | 名詞の単複、冠詞、代名詞の格変化、定形・原形・分詞 |
| [Linearize](src/English/Linearize.agda) | 助動詞の配置、語順、文頭の大文字化と句読点 |
| [Parse](src/English/Parse.agda) | 語形と語順に合う構文木の列挙、未知語の報告 |
| [DSL](src/English/DSL.agda) | 前置・中置・後置と mixfix 記法による例文の組み立て |

## 実装の範囲

- HPSG の素性構造の一部を型で近似しています。1つの VP が保持する非主語の空所は最大1個です。
- wh 句は *who* と *which* ＋可算名詞、関係節は普通名詞を修飾する制限用法の *that* 節を扱います。
  *what*、関係代名詞の省略、前置詞を伴う wh 句の前置、埋め込み疑問文、定形補文を越える主語の取り出しは未実装です。
- `meaning` は暗黙の一般人と省略された動作主を暫定的に `personE` で代表させています。`scope` は節をまたぐ量化や程度の閾値を扱いません。
- 有生性などは小さな固定の語彙表で与えています。擬人化、比喩、語義や文脈による違いは今後の課題です。
- 証明の対象はこの断片に明記した仮定から導かれる性質です。自然言語としての容認度は例文と照らし合わせて改善していきます。
