# english-agda

英語の語順や語形を一か所変えると、どの構文が成立し、どんな読みが残るでしょうか。
このリポジトリでは英文を解析し、得られた構文木から英文と意味表示を作り、期待する結果を Agda の型と証明で検査します。

| 英文 | 検査できること |
|---|---|
| *John, my brother, lives here.* | [同格と名詞の内容節](#同格と名詞の内容節)。*My friend John lives here.* とコンマの働きを比べる |
| *Mary reads a book every day.* | [副詞的目的格と数量句](#副詞的目的格と数量句)。目的語と頻度を表す名詞句の違いを見る |
| *Don't be late!* | [命令文と否定命令](#命令文と否定命令)。省略された *you* と、原形の *be* に付く *do not* を確かめる |
| *Mary asked, "Did John leave?"* | [直接話法と間接話法](#直接話法と間接話法)。*Mary asked whether John had left.* と語順や時制を比べる |
| *I called him to tell him that I couldn't go to the party.* | [電話の相手と伝える相手](#電話の相手と伝える相手)。最初の *him* を省くと主節が SVO から SV に変わる |
| *Whoever Mary sees wins.* | [複合関係詞と譲歩節](#複合関係詞と譲歩節)。節全体は *wins* の主語、*whoever* は *sees* の目的語 |
| *What a good book it is!* | [感嘆文](#感嘆文と程度を尋ねる疑問文)の *what* に続く名詞句が、*is* の補語に対応する |
| *Mary looks happy.* | [連結動詞と主格補語](#連結動詞と主格補語)。*Mary looks at John.* と比べて、主語の様子と視線の対象を見分ける |
| *This is a book.* | [基本五文型](#名詞句と基本五文型)の SVC。*This* は単独で主語になり、*a book* は主語を説明する |
| *The book is easy enough for Mary to read.* | [程度表現](#程度表現と冠詞の位置)の *enough* は形容詞の後ろ。Mary が読む人で、主語の本が読む対象 |
| *I have a book to read.* | [不定詞の形容詞的用法](#不定詞の各用法)。読む人は I、読む対象は a book |
| *The boy reading a book is John.* | [分詞による名詞修飾](#分詞による名詞修飾)。*reading a book* が *boy* を説明し、主節の動詞は *is* |
| *John left so that Mary could see him.* | [目的の不定詞と副詞節](#目的の不定詞と副詞節)。*John left in order to see Mary.* と比べて、誰が見るのかを確かめる |
| *John tried not to leave.* | [不定詞の否定](#準動詞の否定と目的句の位置)。*John did not try to leave.* と比べて、何を否定しているかを読む |
| *Reading books is fun.* | [動名詞節](#動名詞と分詞の見分け方)全体が主語。*books* が複数でも *is* を使う |
| *Weather permitting, we will go.* | [独立分詞構文](#分詞構文と独立分詞構文)。*permitting* の主語は *weather*、*will go* の主語は *we* |
| *Tom left his office tired.* | [二次述語](#主語を説明する二次述語)の *tired* が、その場を離れたときの Tom の状態を表す |
| *He's read this book.* | [短縮形](#短縮形を展開する)の *'s* はこの文では *has*。*He's left.* では *is* と *has* の両方が残る |
| *If I were you, I'd leave.* | [仮定法の *were*](#仮定法と条件文) を使う条件節と、*would* を使う帰結節を見分ける |
| *Mary should have left.* | [法助動詞と完了](#法助動詞の読みを比べる)で、後悔・非難と予想の読みを比べられる |
| *I saw the boy reading a book.* | [知覚動詞](#知覚と使役の目的格補語)の補語にする SVOC と、*boy* を修飾する SVO を切り替えられる |
| *Mary finds the book easy to read.* | [判断の対象](#判断を表す-find-と-see-as)の *the book* が *read* の目的語に対応する |
| *I believe him to be a teacher.* | [ECM](#ecm-と定形補文) では不定詞の意味上の主語に目的格の *him* を使う |
| *I found it difficult to leave.* | [形式目的語](#形式主語と形式目的語)の *it* と、立ち去る場所を指す *it* の2通りを比較できる |
| *John is easy to persuade.* | [Tough 構文](#主語要求と空所)で John は説得される側になる |
| *John reads more books than Mary does.* | [比較節](#副詞と形容詞の比較)で省略された動詞と、何の数を比べるかを確認できる |
| *One of the oldest books is red.* | [最上級](#副詞と形容詞の比較)を含む *books* は複数。主語全体は *one* に合わせて単数 |
| *Never have I seen such a thing.* | [否定語の前置](#倒置強調分裂文)で *have* が主語の前に出る平叙文 |
| *It was the book that Mary read.* | [分裂文](#倒置強調分裂文)の焦点と、関係節が修飾する名詞句を比べられる |
| *Which book did Mary read?* | 直接疑問文では *did* が Mary の前に出る |
| *Mary saw John and Tom read this book.* | [名詞句の等位接続](#名詞句の等位接続)。*and* が二人の名前を結ぶ読みと、二つの節を結ぶ読みで *read* の形が変わる |
| *How many books did Mary read?* | [個数と量の疑問句](#個数と量の疑問句)。*How much water did Mary drink?* と比べて、名詞の種類と疑問句全体の役割を見る |
| *Whose book did Mary read?* | [所有格と前置詞を伴う疑問句](#所有格と前置詞を伴う疑問句)。尋ねているのは持ち主で、*read* の目的語は *whose book* 全体 |
| *Where does John live?* | [疑問副詞と数量の疑問文](#疑問副詞と数量の疑問文)。*I know where John lives.* と比べて、主語と動詞の順を見る |
| *Does John know which book Mary read?* | [間接疑問文](#間接疑問文)を含むときは主節だけが倒置する |
| *Does John know which book did Mary read?* | 埋め込み節も倒置すると、この文法では解析候補がなくなる |
| *This book sleeps.* | [構文木](#一つの構文木から英文と意味を得る)は作れるが、*sleep* の主語の選択制限に違反する |
| *Every student read a book.* | 一つの構文木から[二つの読み](#量化と作用域)を作り、有限モデルで真偽を比べる |

対象は登録済みの語彙と構文です。自然な英語でも、未実装の用法には解析候補が出ません。
[対応表](coverage.md)で検査済みの範囲を、[開発計画](plan.md)で今後の順序を確認できます。

- **試す**　[実行方法](#実行方法) ／ [英文の解析](#英文から構文木を探す) ／ [例文の追加](#例文を追加する) ／ [形容詞の追加](#一般形容詞を追加する) ／ [動詞の登録](#動詞の語義と補語を登録する)
- **文を組み立てる**　[名詞句と五文型](#名詞句と基本五文型) ／ [同格と内容節](#同格と名詞の内容節) ／ [助動詞と態](#定形節助動詞態) ／ [補文](#補文を選ぶ語彙) ／ [不定詞](#不定詞の各用法) ／ [主語要求と空所](#主語要求と空所)
- **節を広げる**　[wh 疑問文と関係節](#wh-疑問文と関係節) ／ [複合関係詞と譲歩節](#複合関係詞と譲歩節) ／ [間接疑問文](#間接疑問文) ／ [命令文](#命令文と否定命令) ／ [話法](#直接話法と間接話法) ／ [感嘆文](#感嘆文と程度を尋ねる疑問文) ／ [修飾と比較](#修飾と比較) ／ [副詞的目的格](#副詞的目的格と数量句) ／ [程度と冠詞](#程度表現と冠詞の位置) ／ [接続と省略](#節の接続と省略) ／ [仮定法](#仮定法と条件文)
- **読みを調べる**　[量化と作用域](#量化と作用域) ／ [再帰代名詞](#再帰代名詞の束縛) ／ [証明とモジュール](#何を証明しているか)

## 実行方法

Agda と GNU Make を使います。Agda 標準ライブラリは不要です。
mise を使う場合は、リポジトリのルートで [mise.toml](mise.toml) の Agda を用意してテストを実行できます。

```bash
mise install
mise exec -- make test
```

Debian 13 のパッケージを使う場合は `sudo apt-get install agda-bin make` で準備できます。
Agda が PATH にあれば、以下のコマンドを直接実行できます。ビルドは Agda の型検査です。

| コマンド | 内容 |
|---|---|
| `make` または `make build` | `test/Positive.agda` と依存するモジュールを `--safe` で型検査 |
| `make test` | ビルドと153件の失敗例の検査をまとめて実行 |
| `make viewer` | ブラウザで開ける `_build/tree-demo.html` を生成 |
| `make test-viewer` | ビューアを生成し、構文木の表示と名詞句の位置を検査 |
| `make clean` | ビューアの生成物と各バージョンの Agda のキャッシュを含む `_build/` を削除 |

`make test` は `bash scripts/test.sh` を実行します。
GitHub Actions でも Debian trixie の Agda 2.6.4.3 と公式バイナリの 2.9.0 で同じスクリプトを実行します。
各失敗例で終了コード 42、診断の発生元ファイル、失敗理由を照合します。
不一致の場合は両辺の順序と型を、インスタンス探索の失敗では要求された型を確認します。
Agda 2.9.0 ではエラー名も照合します。

個別に試す場合はプロジェクトのルートで実行します。最後のコマンドは意図的に失敗します。

```bash
agda --no-default-libraries --safe test/Positive.agda
agda --no-default-libraries --safe test/negative/ToughPassive.agda
```

## 英文から構文木を探す

### ブラウザで試す

ビューアを作るときは Agda 2.9.0 と Node.js（24 で動作確認）を使います。`make viewer` を実行し、
`_build/tree-demo.html` をブラウザで開きます。WSL からは次のコマンドで Windows 側に渡せます。

```bash
explorer.exe "$(wslpath -w "$PWD/_build/tree-demo.html")"
```

更新後は同じタブで再読み込みします。HTML には Agda から生成した解析器が入っており、入力は端末内で処理されます。
英文を入力して「解析する」を押すと、入力欄の直下に構文木が出ます。枝を折りたたみ、複数の候補を切り替えたり、元の `ParseResult` を確認したりできます。

右の「文法別の例文集」で章の見出しを押すと、その章の例文を開閉できます。例文を押すとすぐに解析します。
幅が狭い画面では「例文集」から開き、例文を選ぶと解析結果に戻ります。[例文の一覧](viewer/examples.mjs)は章ごとにボタン名と入力する英文を組にしてあります。

[名詞句や感嘆・譲歩の句](#程度表現と冠詞の位置)、[数量句](#副詞的目的格と数量句)だけを試すときは、`three hours`、`such an old book`、`whatever Mary recommends`、`what a good book` のように通常の小文字で入力し、文末記号を付けません。
「句の構文木」と表示され、Agda が返した句の候補も確認できます。

表示対象は構文です。候補0件には未対応の用法も含まれ、候補があっても意味の自然さまでは保証しません。

### Emacs で試す

Emacs の agda2-mode で [test/Positive.agda](test/Positive.agda) を開き、`C-c C-l` で読み込みます。
`C-c C-n` で `parse "She examines him."` を正規化すると、次の `recovered` の右辺が得られます。
同じ操作で `linearize knows-which present-affirmative` を評価すると、`"John knows which book Mary read."` が得られます。

[english-agda.agda-lib](english-agda.agda-lib) は `src`、`test`、`test/negative` をモジュールの検索先に指定します。
失敗例を開いたときも `C-c C-l` で意図した型エラーまで進み、解決済みの名前から `M-.` で定義を参照できます。

`Analysis` は構文木と、その木をどう発話するかを指定する `ClauseForm`、綴りの指定を持ちます。
`analysis s f` は綴りの指定が空の `written s f []` を表すパターンです。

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
| `*They examines him.` / `*She examine him.` | 主語と動詞が一致せず `rejected`。主語の人称・数を表示 |
| `*Her examines him.` / `*She examines he.` | それぞれ主格・目的格を満たさず `rejected` |
| *This book sleeps.* | 解析は1件。文字どおりの読みは `Literal` が排除 |
| *She glorps him.* | 語彙にない最初の単語を `unknown-word "glorps"` として返す |

文を解析する `parse` は文頭の大文字、単語間の空白1個、文末記号（平叙文は `.`、疑問文は `?`、[命令文](#命令文と否定命令)と[感嘆文](#感嘆文と程度を尋ねる疑問文)は `!` または `.`）を含めて生成時の表記を要求します。
[直接話法](#直接話法と間接話法)では `Mary said, "I am happy."` のように文末記号の後で引用符を閉じます。
[短縮形](#短縮形を展開する)は直線のアポストロフィ `'` と曲線の `’` のどちらでも入力できます。
候補がない場合だけ、大文字・小文字を区別せずに未知語を調べます。
語彙にない語があれば `unknown-word`、すべての語が既知でも解析できなければ `rejected` を返します。
例えば *John enjoys reading.* は自動詞の *read*（読書をする）で解析できます。*John enjoys examining.* は、この断片の *examine* が目的語を要求するため `rejected` になります。
VP や名詞句の内部に再帰するときは、上位の述語や主要部を少なくとも1語消費しています。
そのため入力の語数から探索の深さの上限を決められます。

### 短縮形を展開する

ビューアの「’s の2つの読み」で *He's left.* を開き、**He is** と **He has** を切り替えてください。
構文木には展開した語が並び、右側には元の英文、短縮した箇所と展開形、展開した英文が出ます。

| 入力 | 展開形 | 読み分けの手掛かり |
|---|---|---|
| *I'll read this book.* | *I will read this book.* | *will* の後は原形 |
| *I’ve read this book.* | *I have read this book.* | 完了の *have* の後は過去分詞 |
| *I'd left.* | *I had left.* | *left* は過去分詞 |
| *I'd leave.* | *I would leave.* | *leave* は原形 |
| *If he'd left, she'd have left.* | *If he had left, she would have left.* | 条件節の *had* と帰結節の *would*。後者に続く *have* は原形 |
| *I'd read the book.* | *I had read the book.* / *I would read the book.* | *read* は過去分詞 /red/ と原形 /riːd/ が同じ綴り |
| *Where's John?* | *Where is John?* | 場所を尋ねる *where* が *be* の補語 |
| *Where's John been?* | *Where has John been?* | 完了の *has* が過去分詞 *been* を選ぶ |
| *He's happy.* | *He is happy.* | 形容詞が補語 |
| *He's reading a book.* | *He is reading a book.* | *be* と現在分詞で進行形 |
| *He's read this book.* | *He has read this book.* | *read* が目的語 *this book* を取る。この受動の語義では目的語をもう一つ取れない |
| *He's left.* | *He is left.* / *He has left.* | 他動詞の受動と自動詞の完了。どちらの木も残す |
| *John's reading books is fun.* | *John's reading books is fun.* | 動名詞の意味上の主語を表す所有格 |
| *John's reading books.* | *John is reading books.* | *John* が進行形の主語 |

*He's left.* で優先する読みは文脈によります。この断片での受動は、場所を離れる *leave* の他動詞の枠から機械的に作っています。
この語義で人を目的語にする自然さや、残された状態を表す形容詞の読みは扱いません。

否定も短縮できます。*He's not happy.* と *He isn't happy.* はどちらも *He is not happy.* と同じ木になります。
*He can't read it.* の展開形は *He cannot read it.* です。倒置があると、展開後の *not* は主語全体の後ろに来ます。

| 入力 | 展開形 |
|---|---|
| *Why didn't John leave?* | *Why did John not leave?* |
| *Can't he read it?* | *Can he not read it?* |
| *Aren't I tired?* | *Am I not tired?* |
| *Which book doesn't John read?* | *Which book does John not read?* |
| *Who doesn't read this book?* | *Who does not read this book?* |
| *Aren't the boys who don't read books tired?* | *Are the boys who do not read books not tired?* |

[短縮形の表](src/English/Contractions.agda)には *'m / 're / 's / 've / 'll / 'd* と、*be / do / have*、一部の法助動詞の否定形があります。
*mustn't / shan't / shouldn't / oughtn't / needn't / daren't* も展開できます。所有の *have* の短縮は未対応です。
「’d の2つの読み」で *I had* と *I would* を切り替えると、*read* の発音も確認できます。
短縮形の用法は Cambridge の[解説](https://dictionary.cambridge.org/grammar/british-grammar/contractions)も参照してください。

Agda では `parse "He's left."` の各候補 `a` に対して、次の値を比較できます。

- `reproduce a` は元の綴りを、`reproduce (expanded a)` は展開形を生成します。`wording a` で各語の対応を確認できます。
- `Analysis.edits a` には短縮位置と種類、アポストロフィの形を記録します。所有格の曲線のアポストロフィも復元します。
- `expanded` は綴りの指定だけを外します。構文木と `ClauseForm` が保たれ、意味と作用域が変わらないことを [Positive.agda](test/Positive.agda) で検査しています。

### 解析が止まった位置を読む

失敗時の `ParseResult` を従来の `analyses []` から `rejected (stopped 読めた部分 残り 期待したもの)` に変更しました。
例えば `parse "This are a book."` は次の値になります。

```text
rejected (stopped ("This" ∷ []) ("are" ∷ "a" ∷ "book" ∷ [])
                  (finite-verb (agr third singular)))
```

*This* まで読んだところで三人称単数に合う動詞を探しています。現在形の *be* なら *is* です。
*She examines.* は文末で目的語が必要な `required-object`、*John is easy to persuade him.* は
目的語がすでに埋まり空所を作れない `required-gap` です。ビューアでは「倒置の誤り」も試せます。

短縮した語は入力どおりに数えます。`I’ll reads this book.` なら2語目の *reads* に原形が必要です。`They’s happy.` のように短縮した部分で一致に失敗すると1語目全体を示します。
表記の確認後、同じ文法で最も先まで進んだ候補の一つを示します。同じ位置では主語と助動詞の一致や補文の形など、構文に応じた診断を優先します。
この位置は誤りの原因と一致するとは限りません。*It is difficult that Mary reads the book.* では *that* の位置で止まり、
`infinitival-evaluation` が *difficult* に続く[不定詞節](#形式主語と形式目的語)を案内します。
既知語で構文が成立しなかったことだけを検査するには `known-rejection (parse s) ≡ true` を使います。
未知語はこの検査を通りません。名詞句専用の `parse-np` は従来どおり候補のリストだけを返します。

### 代名詞の解釈

指示対象は解釈時に `ρ : Pronoun → Entity` で与えます。例えば `ρ sheP = maryE`、`ρ heP = johnE` なら、
*She examines him.* の意味は `two examineV maryE johnE` です。*It sleeps.* の `pro itP` は天候の `it` と区別します。
この文の木は一つですが、`it` が鹿を指せば `Literal` が成立し、本を指せば成立しません。

人称代名詞の *they* を複数として扱い、複数の指示対象も一つの `Entity` で代表させます。[*John and Mary*](#名詞句の等位接続) のように両方が明示されていれば、`groupE johnE maryE` として二人の内訳も残します。
通常の文脈は同じ代名詞に同じ指示を与えます。[直接引用と目的の不定詞節](#直接話法と間接話法)では、解釈に使う文脈を切り替えられます。[再帰代名詞](#再帰代名詞の束縛)は局所的な主語に従います。

## 例文を追加する

次の内容を `test/Example.agda` に保存して
`agda --no-default-libraries --safe test/Example.agda` を実行します。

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

### 一般形容詞を追加する

まず [Adjectives.agda](src/English/Adjectives.agda) で `Adjective` に語義を表す名前を加え、`adjective-entry` にその語の情報を1行分書きます。
たとえば *hungry* の登録は次のようになります。

```text
adjective-entry hungryA =
  lexeme "hungry" (inflected-pair "hungrier" "hungriest") (arg experiencer sentient) permitted no-units
```

| 項目 | この語での指定 | どこで使うか |
|---|---|---|
| 原級 | `"hungry"` | *the hungry boy* や *Tom is hungry.* |
| 比較変化 | `inflected-pair "hungrier" "hungriest"` | *hungrier than Mary* や *the hungriest boy*。*more / most* を付ける語では `with-more` を選ぶ |
| 意味役割と選択制限 | `arg experiencer sentient` | 空腹を感じる主体を `Literal` で検査する |
| 主語の状態を表す二次述語 | `permitted` | *Tom came home hungry.* の *hungry* が帰宅時の Tom の状態を表す |
| 数量表現 | `no-units` | この語義には年齢や長さの単位を付けない。*old* は年齢と年齢差、*young* は年齢差を許す |

[Inventory.agda](src/English/Inventory.agda) の `enumerate` が型検査時に全ての識別子を列挙します。
[Lexicon.agda](src/English/Lexicon.agda) の `collect` はその一覧を一度たどり、各語を該当する全ての用途に振り分けます。
`state-predicates` や `scales` への追記は不要です。新しい識別子の登録情報やレコードの必須項目が欠けていると型検査に通りません。

用法の指定はこの断片での判断です。移動時の主語を説明する形容詞として、次の違いを試せます。

- *Tom came home hungry.* は解析でき、*This book came home hungry.* にも同じ構文木の形を与えます。本が空腹を感じるという読みは `Literal` で排除します。
- *Tom arrived careful.* では、この断片は *careful* を主語の状態を表す二次述語の対象外（`excluded`）としています。動作の仕方を表す *Tom arrived carefully.* や、補語にする *Tom is careful.* は解析できます。
- *Tom arrived famous.* の `famousA` はこの位置での用法が未判断（`undecided`）です。ビューアでも未判断と表示します。*She came home a famous singer.* では名詞を修飾しているので解析できます。

同じ綴りに別の品詞がある場合もあります。*Tom came home fast.* は、形容詞の二次述語としての用法が未判断でも、様態を表す副詞の *fast* で解析できます。

対象は一般形容詞です。*easy to read* のように特定の補文や空所を要求する用法には [Tough 構文などの型](#主語要求と空所)が別にあります。
追加後は [Positive.agda](test/Positive.agda) に綴り・構文・意味の対比例を書き、`make test` と `make test-viewer` で確認します。

### 動詞の語義と補語を登録する

*call* の綴りと活用は一組です。同じ *called* を使っても、次の文では必要な語句が変わります。

| 例 | 文型 | 動詞が取る語句 |
|---|---|---|
| *I called.* | SV | 電話の相手を言わずに文が完結する |
| *I called him.* | SVO | *him* が電話の相手 |
| *I called him Ben.* | SVOC | *him* が呼ばれる人、*Ben* がその人を指す呼び名 |

[Verbs.agda](src/English/Verbs.agda) の `VerbLemma` に見出し語の識別子を加え、`verb-entry` にその語の活用と用法をまとめて書きます。
例えば *call* には電話と命名の二つの語義を登録しています。

```text
verb-entry callL = entry (conjugation "call" "calls" "called" "calling" "called")
  (listed (frame phoneSense (arg agent sentient) permitted undecided))
  (listed (frame phoneSense (arg agent sentient , arg recipient animate) permitted undecided))
  (listed (frame nameSense (arg agent sentient , arg theme any) undecided undecided))
  unassessed-particles
```

- `conjugation` には原形・三単現・過去形・現在分詞・過去分詞を順に書きます。*read* のように同じ綴りが複数の位置に現れても、それぞれの形を検査します。
- 次の三つは順に SV、SVO、名詞句を補語に取る SVOC の欄です。各欄で登録済みの `listed`、この断片で対象外と判断した `ruled-out`、未判断の `unassessed` を明示します。後の二つからは木を構築できません。
- 最後の `separable` 欄では不変化詞ごとに用法を指定します。`unassessed-particles` は全組み合わせが未判断という指定です。*turn* では *on* と *off* にそれぞれ異なる語義を登録しています。
- `frame` には語義、項の意味役割と選択制限、目的の不定詞の可否、主語の状態を表す二次述語の可否を書きます。最後の二つは `permitted`、`excluded`、`undecided` のいずれかです。電話の相手が有生かどうかは [`Literal` で検査](#電話の相手と伝える相手)します。

`enumerate` が全見出し語を列挙し、`index-uses` が許可された用法を [Lexicon.agda](src/English/Lexicon.agda) の `intransitives`、`binary-lexicon`、`object-predicators noun-C` に集めます。
[分離できる句動詞](#句動詞と前置詞を取る動詞)も、見出し語と不変化詞から同じ関数で `particle-verbs` に集めます。
用法ごとの候補リストに同じ語を手で追記する必要はありません。既存の `phoneV`、`phoneObjectV`、`callV` はそれぞれの用法を指す Agda のパターンです。

目的句の付く主節を直接組み立てるときは、従来の `Motion` と `motion-head` に代わって、`PurposeVerb subject-only` と `sv-head` を使います。
目的語を伴う主節には `svo-head` を使います。`purpose coming` などの略記と `phone-head` を使う例はそのまま書けます。

この方式で登録したのは *call / leave / read / drink / arrive / come / go / pick / turn* の9語です。現在、各欄に登録できる語義は一つです。
同じ文型で語義を複数持つ語、節や前置詞句を取る用法、ほかの動詞クラスの移行は今後の課題です。
`make test-viewer` では句動詞3用法を含む15用法で活用を検査し、目的の不定詞を許す用法ではそれを付けても主節の動詞と目的語が同じ木に戻ることを確認します。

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
| `pro thisP` / `pro thatP` | This is a book. / That is an apple. |
| `pro theseP` / `pro thoseP` | These are books. / Those are students. |
| `common thisD plain bookN` | This book is old. |
| `common thatD plain bookN` / `common thoseD plain bookN` | That book is old. / Those books are old. |
| `common theseD plain bookN` | These books are old. |
| `common theseD (modified oldA) personN` | These old people sleep. |
| `common aD (modified oldA) bookN` | John reads an old book. |
| `common aD (modified redA) appleN` | Mary eats a red apple. |
| `common everyD plain studentN` | Every student reads a book. |
| `common thisD plain waterN` | This water is red. |

単独の *this* は指示代名詞で、指示対象は文脈 `ρ thisP` が与えます。*this book* の *this* は名詞を伴う限定詞です。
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
| SVC | `pro thisP does (copular-np a-book)` | This is a book. |
| SVO | `john does (read-book this-book)` | John reads this book. |
| SVOO | `pro theyP does (double-object giveV mary a-book)` | They gave Mary a book. |
| SVOC | `john does (object-predicate makeV mary happyA)` | John made Mary happy. |
| SVOC | `pro theyP does (object-nominal makeV mary (common aD plain teacherN))` | They made Mary a teacher. |

`a-book` は [テスト](test/Positive.agda) で定義した `common aD plain bookN` です。
*gave Mary a book* では Mary が本を受け取ります。*made Mary a teacher* では Mary 自身が教師になります。
[English.Patterns](src/English/Patterns.agda) の `main-pattern` は解析結果の木から文型を取り出します。
複文では主節、節の等位接続では最初の節を選びます。対象外の構造は `other` です。[各位置に置ける句・節](coverage.md#五文型の各位置)も参照してください。

SVC と SVOC の補語には形容詞と名詞句を、SVC では[不定詞節](#不定詞の各用法)や[動名詞節](#動名詞と分詞の見分け方)も使えます。*Mary is happy.* と *John made Mary happy.* のどちらでも、
*happy* が表す性質は Mary に帰属します。*John made this book happy.* も構築・解析できますが、
*happy* が感覚や意識を持つ対象を要求するため `Literal` は成立しません。
名詞句では *John is a student.* と *John is a book.* の両方を解析し、後者を `nounFrame` の有生性の制限で除きます。
これは粗い意味分類です。実際に John が学生かどうかや、名前と人物が一致するかは判定しません。

*make* は状態や身分を変える用法のほかに、下で説明する使役の原形不定詞も取ります。*keep* には形容詞、*call* には *They call him Ben.* のような名詞句の補語を登録しています。
補語の代名詞には口語の *It is me.* のような目的格を採用しました。主語と動詞の一致、名詞句内の数を検査します。
*They are a problem.* のような例もあるため、主語と名詞句補語の数を一律に一致させる規則は置いていません。
そのため *These are a book.* のように通常の読みでは不自然な例にも木ができます。

### 連結動詞と主格補語

ビューアの「文の基本と五文型」で、*Mary* の後の動詞と、その後ろの句の働きを比べてみてください。

| 英文 | 文型 | 誰について何を述べるか |
|---|---|---|
| *Mary became a teacher.* | SVC・名詞句 | 教師になったのは Mary |
| *Mary became happy.* | SVC・形容詞 | 幸せになったのは Mary |
| *Mary looks happy.* | SVC・形容詞 | 幸せそうに見えるのは Mary |
| *Mary looks at John.* | SV ＋ 前置詞句 | Mary が視線を向ける先は John |

最初の3文では、補語 C の「意味上の主語」に Mary が現れます。
[主格補語](https://dictionary.cambridge.org/us/grammar/british-grammar/subject-complements)の表す性質や身分を主語に帰属させ、
`meaning` はその上に変化（`change-of-state`）か見え方（`appearance`）を記録します。
*This book became a teacher.* も構文木は作れますが、この断片では *teacher* が人を要求するため `Literal` は成立しません。

最後の文で [*look*](https://dictionary.cambridge.org/dictionary/english/look) が選ぶのは *at John* です。
五文型ではこれを SV に前置詞句が続く形と数えます。*John* は *at* の目的語で、
*Who does Mary look at?* では *at* の後ろの空所が *Who* に対応します。

*Is Mary happy?* と *Does Mary look happy?* はどちらも SVC です。
*become* と *look* は一般動詞として活用するので、単純形の諾否疑問文や否定文では
*Did Mary become a teacher?* や *Mary does not look happy.* のように *do* が時制と一致を担います。
[語彙の `linkFrame`](src/English/Lexicon.agda) で活用と補語の種類を指定し、*look at* も *look* の活用を共有します。

この段階で登録した連結動詞の形容詞補語は一般形容詞1語です。
[*look* に名詞句を直接続ける木](test/negative/LookNominal.agda)と[天候の虚辞を主語にする木](test/negative/LinkWeather.agda)は型検査に失敗します。
*It looks happy.* のように何かを指す代名詞の *it* は主語にできます。
*look like a teacher* や *look a fool* のようなほかの用法、*look happier* のような比較級は未対応です。

### 句動詞と前置詞を取る動詞

ビューアの同名の章で、まず *it* の位置を比べてみてください。
[*pick up* のような句動詞と *look at* のように前置詞を取る動詞](https://dictionary.cambridge.org/grammar/british-grammar/phrasal-verbs)では、目的語が結び付く先が違います。

| 英文 | 構文木で見るところ |
|---|---|
| *Mary picked up the book.* | SVO。*up* は句動詞の不変化詞で、その後の *the book* が直接目的語 |
| *Mary picked the book up.* | 同じ SVO。*the book* が *pick* と *up* の間に入る |
| *Mary picked it up.* | 人称代名詞 *it* は間に置く |
| *Mary looked at it.* | SV ＋ 前置詞句。*it* は前置詞 *at* の目的語なので *at* の後ろに置く |

この断片では *pick up*（拾い上げる）、*turn on / off*（電源を入れる・切る）を扱います。
`particle-first` と `transitive (phrasal …)` は語順を区別しつつ、同じ動詞と同じ二つの項から意味表示を作ります。
[語順を変えても意味が一致すること](test/Positive.agda)は、登録されたすべての組み合わせについて証明しています。
人称代名詞には対比の強勢がないと仮定し、*Mary picked up it.* を退けます。
再帰代名詞も *Mary picked herself up.* の順です。指示代名詞の *this* などは単独で強勢を持てると考え、両方の位置を許しています。

*Mary picked her up.* と *Mary picked up her book.* の違いは、目的語の範囲です。
前者の *her* は単独で目的語になります。後者では *her book* が一つの名詞句なので、*up* の後ろにも置けます。

| 空所 | 疑問文 | 関係節を含む名詞句 |
|---|---|---|
| 句動詞の直接目的語 | *Which book did Mary pick up?* | *the book Mary picked up* |
| 前置詞の目的語 | *Which book did Mary look at?* | *the book Mary looked at* |
| 前置詞句全体を前へ | *At which book did Mary look?* | *the book at which Mary looked* |

*up* は *which book* と前置詞句を作れないので、*Up which book did Mary pick?* は解析できません。
直接目的語が空所になるときは二つの語順が同じ形になるため、`object-gap` の木を一つだけ返します。
*The book is easy to pick up.* でも、この空所に *the book* が対応します。

*The book was picked up by Mary.* では直接目的語が、*The book was looked at by Mary.* では *at* の目的語が主語になります。
[前置詞の目的語が主語になる受動態](https://opentextbooks.library.arizona.edu/english406/chapter/verbs-ii-modality-mood-voice/)は、今のところ *look at* と *talk to* に許可しています。
ほかの組み合わせは未判断です。*pick* や *turn* 単独の用法は未登録で、既存の *give up* は自動詞用法だけを扱います。

### 同格と名詞の内容節

ビューアの「名詞句・同格・内容節」で、次の文を比べられます。

| 例文 | 二つの表現の関係 |
|---|---|
| *My friend John lives here.* | *my friend* が誰かを *John* で特定する。全体が主語 |
| *My brother, John, lives here.* | *my brother* に名前を補足する |
| *John, my brother, lives here.* | *John* に話し手との関係を補足する |
| *Mary saw John, my brother.* | 目的語 *John* への補足が文末まで続く |

**一人を二通りに表す**　上の例では、名前と説明を一つの名詞句 `apposed` にまとめます。
ビューアでは名前で特定する読みを「限定同格」、コンマで区切って説明を添える読みを「補足同格」と表示します。
文の途中の補足を閉じるコンマは、文末ではピリオドなどに吸収されます。書き言葉での区別は Cambridge の [Apposition](https://dictionary.cambridge.org/grammar/british-grammar/apposition) を参照してください。

*John, my brother, examines himself.* では、主語、話し手の兄弟、再帰代名詞の指示対象がすべて John になります。
`brother-roles` はこの同一指示を、`brother-binding` は *himself* を含む綴りの往復を検査します。
この断片では人名に単数の所有格付き名詞句を組み合わせます。人名の後ろには *Mary, a famous singer,* のような不定冠詞付きの補足も置けます。
*John, a book, lives here.* も構文木はできますが、John を本とする読みは `Literal` を満たしません。

**名詞の後の that**　名詞の内容を文で示す形も「同格の that」と呼ばれます。この実装では、名詞が選ぶ内容節（`with-content`）として扱います。
[名詞の補部と後置修飾](https://dictionary.cambridge.org/grammar/british-grammar/noun-phrases-dependent-words)を見分けるには、節の中で名詞が果たす役割を調べます。

| 名詞句 | 節内の構造 | 読み |
|---|---|---|
| *the news that Mary arrived* | Mary arrived. | Mary が着いたという知らせ。接続詞 *that* |
| *the news that Mary heard* | Mary heard **the news**. | Mary が聞いた知らせ。目的格の関係詞 *that* |
| *the news that Mary heard it* | Mary heard **it**. | Mary がそれを聞いたという知らせ。接続詞 *that* |

最後の2行は *it* 一語の違いです。*heard* の目的語が *it* で埋まると、そこに *the news* を入れる空所は残りません。
`noun-clause` は `VP k closed` を要求します。天候の *it* などの主語要求は節内で満たします。

**二つの木が残る例**　*The news that Mary left is good.* の *left* には自動詞と他動詞の登録があります。
「内容節・空所なし」は Mary が立ち去ったという知らせを表します。「関係節・目的語」は *Mary left the news* と対応します。
この断片にある他動詞の *leave* は立ち去る場所に物理的な対象を求めます。知らせは情報なので、二つ目の木は `Literal` を満たしません。
`news-readings` と `no-literal-news-location` がこの対比を検査します。伝言を残す意味の *leave* は未登録です。

**省略の範囲**　[目的格の関係詞](#制限用法の関係詞と省略)は *the news Mary heard* のように省略できます。
内容節については [語彙の規則](src/English/Lexicon.agda) `licenses-content` で *news / fact / idea* に *that* 節を許し、*the fact (that) Mary arrived* のように *fact* で省略も許します。
*news / idea* に続く内容節では *that* を明示する、というのは今回の断片の仮定です。文体や話者、節の位置による許容度の違いは判定しません。

### 知覚と使役の目的格補語

*I saw him cross the street.* の *cross* の主語は *him* が指す人です。*he crosses* の形をそのまま入れると解析できません。
ビューアで「知覚・原形」と「知覚・現在分詞」を切り替えると、同じ人と動作をどう捉えるかを比べられます。

| 能動 | 受動 | 補語の読み |
|---|---|---|
| *I saw him cross the street.* | *He was seen to cross the street.* | 横断をひとまとまりの出来事として見る |
| *I saw him crossing the street.* | *He was seen crossing the street.* | 横断しているところを見る |
| *I heard her sing.* | *She was heard to sing.* | 歌うのを聞く |
| *They make Mary see it.* | *Mary is made to see it.* | Mary にそれを見させる |

原形不定詞は主節の受動化に伴って *to* 不定詞に変わり、現在分詞は残ります。表の受動文では見た人や聞いた人を省いています。
*He was seen by me to cross the street.* のように *by* 句で明示すると、[テスト](test/Positive.agda) の `event-voice` が能動と受動で意味表示が一致することを示します。

- **補語の選択**　[語彙](src/English/Lexicon.agda)の `eventFrame` で各語義の主語の選択制限、分詞補語の可否、受動化の可否を指定します。*see / hear / make / let / have* は原形を取り、このうち *see / hear / have* には現在分詞と受動の過去分詞も許しています。*I had it fixed by John.* で修理した人は John、修理された対象は *it* です。
- **目的語の要否**　*They make Mary see.* は「メアリーに分からせる」という読みで解析できます。下位の *see* に、*Mary sees.* のように目的語を明示しない「分かる」の語義を登録しています。*They make Mary read.* は自動詞の *read*、*Which book did they make Mary read?* は他動詞の *read* で、後者では疑問句が空所を埋めます。
- **二つの構文木**　*I saw the boy reading a book.* で **SVOC** を選ぶと、少年が読んでいるところを見たという読みになります。**SVO** を選ぶと *the boy reading a book* が一つの名詞句になり、分詞がどの少年かを説明します。*I had the chair fixed.* でも使役の読みと、修理された椅子を持っていたという読みが残ります。
- **断片での仮定**　知覚・使役では上位の述語が出来事を取り、目的格の名詞句が下位の主語要求を満たす分析を採りました。*I heard it raining.* の天候の *it* も扱えます。現在分詞の読みは `aspectual progressive` で近似し、話者が出来事の完了まで知覚したかは判定しません。*let / have* の使役の受動、*make oneself understood* のような結果を表す過去分詞は対象外です。

*Which book has she read?* の *she* を *her* に替えると、現在完了の読みは失われます。一方、*Which book has her read?* には *has* を使役と取る主語疑問文の木が2件残ります。*read* を原形と取れば *her* が読む側、過去分詞と取れば読まれる側です。
どちらも本が使役者になるので `Literal` を満たしません。*Which book did her read?* には構文木もありません。綴りだけからの解析と自然な読みの違いが分かる例です。

### 判断を表す find と see as

| 英文 | 判断する人 | 評価の対象 |
|---|---|---|
| *The book is easy.* | 文に明示されない | 主語の *the book* |
| *Mary finds the book easy.* | Mary | 目的語の *the book* |
| *Mary saw the book as easy.* | Mary | *as* の前の *the book* |

「〜とみなす」の *see* は *as* を伴います。*Mary saw the book.* は本を見たという SVO です。
*Mary finds the book easy for John to read.* の場合、判断するのは Mary、読むのは John で、読まれる対象は *the book* です。
[通常の Tough 構文](#tough-構文で見る人を明示する)と同じ空所を目的語で埋めるため、末尾に *it* を加えると解析できません。
[形式目的語](#形式主語と形式目的語)を使う *Mary finds it easy to read the book.* では、*the book* は *read* の直後に現れます。

### ECM と定形補文

| 英文 | 下位の主語と格 |
|---|---|
| *I believe him to be a teacher.* | 不定詞の主語が目的格 *him* |
| *He is believed to be a teacher.* | 主節の主語が主格 *He* |
| *I believe that he is a teacher.* | 定形節内で主格 *he* |
| *I believe he is a teacher.* | *that* を省いても主格 *he* |

例外的格付与（ECM）の対比を、この断片では [Object Raising](#主語要求と空所) で扱います。五文型の表示は能動の ECM を SVOC とし、意味表示では *believe* が *him* に独自の役割を与えません。
*There is believed to be a problem.* の *there* も下位の存在文の主語要求を満たします。受動は他の受動文と同様、構文木に受動の枝を表示し、五文型の分類は保留します。

*He is believed by Mary to have read the book.* では信じる人が Mary、本を読んだ人が *He* です。
`ecm-voice` は *by* 句に元の主語を置いた場合の意味表示の一致を示します。この断片で上位動詞の動作主を明示する場合、*by* 句を下位の補語の前に置きます。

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
コピュラの *be* や助動詞がある場合は、その動詞を使います。主節の yes/no 疑問文と非主語を問う直接疑問文では定形だけが主語の前に出ます。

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
動作主を省くと、意味解釈では `personE` を使います。

完了・進行・受動を重ねた *might have been being read* のような形は語形の連鎖を検査する例です。
個々の述語が進行形で自然かどうかや、使用頻度は判定しません。

### 法助動詞と準助動詞

「メアリーは出発すべきですか」と「メアリーは出発する必要がありますか」では、疑問文の先頭に来る語が変わります。
ビューアでは前に出た語と、主語の後ろに残った部分を見比べられます。

| 平叙文 | 疑問文 | 形の手がかり |
|---|---|---|
| Mary should leave. | Should Mary leave? | *should* が前に出て *leave* は原形 |
| Mary ought to leave. | Ought Mary to leave? | *ought* が前に出て *to* が残る |
| Mary has to leave. | Does Mary have to leave? | *does* が三人称単数を示し、*has* が *have* に戻る |
| Mary is able to leave. | Is Mary able to leave? | *be* が前に出る |
| Mary needs to leave. | Does Mary need to leave? | 一般動詞 *need* は *to* を伴う |
| Mary need not leave. | Need Mary leave? | 助動詞 *need* では *do* も *to* も使わない |

*Mary dares to leave.* と *Mary dares leave.* では一般動詞 *dare* が三人称単数の形を取ります。疑問文は *Does Mary dare (to) leave?* です。助動詞の用法では *Dare Mary leave?* となります。
用法の比較は Cambridge の [need](https://dictionary.cambridge.org/grammar/british-grammar/need)・[dare](https://dictionary.cambridge.org/grammar/british-grammar/dare)・[ought to](https://dictionary.cambridge.org/grammar/british-grammar/ought-to) も参照してください。

**この断片での扱い**

- `HasForm` は *can/could*、*will/would*、*may/might* に二つの語形を認めます。*must / shall / should / ought / need / dare* はそれぞれ一つの語形を登録し、`present` を無標の形に使います。[過去形の *must*](test/negative/PastMust.agda) や[法助動詞の連続](test/negative/DoubleModal.agda)は型検査に失敗します。過去の義務には *Mary had to leave.*、将来の能力には *She will be able to leave.* を使えます。
- 助動詞 *need / dare* を探す条件は [Clause](src/English/Clause.agda) の `licensed` と `frequency-licensed` で指定します。*not* のある節や倒置の起きる疑問文に加え、*Mary need never leave.* と *Never need Mary leave.* の両方を解析します。否定語を含む主語による認可などは未対応です。この制限は解析時に適用し、手で作った `Inflection` の型だけでは検査しません。
- *have to / need to* には主語要求を引き継ぐ `raise-s-with` を使います。*It has to rain.* の天候の *it* や *There needs to be a problem.* の *there* も扱えます。*be able to* と一般動詞 *dare* は指示対象を持つ主語を要求し、不定詞の動作主と共有します。五文型の表示には下位の述語を使います。

### 法助動詞の読みを比べる

*Mary should have left.* には構文木が1件あり、読みの候補が2件あります。*should* の後の *have* は原形、*left* は過去分詞です。完了は基準時より前の出来事を表します。

| 英文 | 読みの例 |
|---|---|
| *Mary should have left.* | 「出発すべきだった」という振り返り、「もう出発したはずだ」という予想 |
| *Mary must have left.* | 「出発したに違いない」という推量。期限などがあれば「出発を済ませていなければならない」という義務 |
| *Mary must not leave.* | 禁止の読みでは「出発してはいけない」 |
| *Mary need not leave.* / *Mary does not have to leave.* | 必要性の否定。「出発しなくてよい」 |
| *Mary may not leave.* | 「出発しないかもしれない」と「出発は許されていない」 |

[Modals](src/English/Modals.agda) の `ModalReading` は用法、出来事の時、否定の位置を記録します。
[Patterns](src/English/Patterns.agda) の `main-readings a` は解析候補 `a` の主節の読みを返します。
*could* の過去の能力と控えめな可能性や依頼を区別し、*might* の形だけから過去の出来事とは決めません。
読みの候補には文脈を要するものもあります。[条件文](#仮定法と条件文)では条件節と帰結節の組み合わせから *would* などの読みを求めます。
人称や語彙による絞り込み、実際に出発したかどうかの判定は扱いません。[話法の時制の一致](#直接話法と間接話法)は別に候補を表示します。

用法の参考として Cambridge の [should](https://dictionary.cambridge.org/grammar/british-grammar/should)・[could](https://dictionary.cambridge.org/grammar/british-grammar/could)・[may](https://dictionary.cambridge.org/us/grammar/british-grammar/may)、British Council の [許可と義務](https://learnenglish.britishcouncil.org/free-resources/grammar/b1-b2/modals-permission-obligation)があります。

## 補文を選ぶ語彙

同じ「この本を読む」という内容でも、上位の語義に応じて補文の形が変わります。
[Lexicon](src/English/Lexicon.agda) の `ComplementPredicate` は、取れる補文の形を型に持ちます。

| 形 | この断片での語義 | 例 |
|---|---|---|
| `finite-that` | *think*, *say*, *know*, *believe* | Mary thinks that John reads this book. |
| `finite-question` | *wonder*, *know*, *ask* | I wonder whether he will come. |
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
動名詞は単純形と完了形を扱い、主語を共有する場合と、独自の主語を持つ場合を区別します。どちらでも下位に受動の VP を置けます。
例えば *Mary thinks that John enjoys reading this book.* で読むのは John です。

| VP | 生成例 |
|---|---|
| `raise-s-with seemV perfect leave` | John seems to have left. |
| `raise-s-with seemV perfect-progressive (read-book this-book)` | John seems to have been reading this book. |
| `gerund-clause enjoyV simple-ing (passive-by examineV mary)` | He enjoys being examined by Mary. |
| `gerund-clause enjoyV perfect-ing (passive thankV)` | Mary enjoyed having been thanked. |

ここでの *being examined* は受動の動名詞です。名詞の後ろに置くと[分詞による名詞修飾](#分詞による名詞修飾)にも使えます。
進行形の動名詞は未実装です。

## 動名詞と分詞の見分け方

*reading books* の形は同じでも、文中の位置によって役割が変わります。まず文の主語と定形動詞を探してみてください。

| 英文 | *reading books* の働き | 誰が読むか |
|---|---|---|
| *Reading books is fun.* | 動名詞節が主語 S。節全体で単数扱い | 一般の人 |
| *Mary enjoys reading books.* | 動名詞節が目的語 O | Mary |
| *My hobby is reading books.* | 動名詞節が主格補語 C。趣味の内容を説明 | この読みでは私 |
| *John is reading books.* | *is reading* で進行形。主節は SVO | John |
| *The boy reading books is John.* | 分詞句が名詞 *boy* を後ろから修飾 | その少年 |
| *Reading books, Mary left.* | [分詞構文](#分詞構文と独立分詞構文)が主節に状況を付け加える | Mary |
| *John reading books, Mary left.* | 独立分詞構文。分詞節内に主語がある | John |

`ing-subject` や `to-subject`、*my hobby / his job* のような活動名を `eventive` に分類し、`equate-ing` で動名詞節を補語にできます。
この区別により、*John is reading books.* には進行形の木が1件だけ残ります。
完了と受動を組み合わせた *Having been examined by Mary is important.* では、診察したのが Mary です。

*John does not mind **his** reading books.* と *John does not mind **him** reading books.* では、読む人を所有格と目的格でそれぞれ明示しています。
この断片では両方を許し、文体や話者による好みの違いは扱いません。*Her reading books is fun.* は二つの格が同じ綴りになるので、ビューアで2件を切り替えて比べられます。
*John's reading books is fun.* の *'s* は所有格です。

- *enjoy / mind* では動名詞の主語を明示できます。試しに何かをする *try* は主語を共有する語義だけを登録しています。
- *Which book did Mary enjoy reading?* のように、主語を共有する動名詞補文は目的語の空所を上位へ渡せます。
  主語・補語に置く動名詞節と独自の主語を持つ動名詞補文は、内部に空所を残せません。
- *Eating books is fun.* には構文木があります。この語彙では本は食べ物に分類されず、`Literal` は成立しません。

## 不定詞の各用法

まず *to* 以下のまとまりが文のどこに入っているかを見ます。次に、不定詞の動作をする人と、その動作の対象を探します。

| 英文 | 不定詞節の働き | 読み方 |
|---|---|---|
| *To read this book is fun.* | 名詞的・主語 S | 楽しいのは本を読むこと。主節の動詞は単数の *is* |
| *John wants to read this book.* | 名詞的・目的語 O | 読みたいのも、読むのも John |
| *The goal is to read this book.* | 名詞的・主格補語 C | 本を読むことが目標 |
| *To live is to learn.* | 名詞的・S と C | 生きることと学ぶことを結び付ける |
| *I have a book to read.* | 形容詞的・*book* を修飾 | *I read the book* の目的語が *book* |
| *I have a chair to sit on.* | 形容詞的・*chair* を修飾 | *I sit on the chair* の前置詞 *on* の後ろが空所 |
| *John came to see Mary.* | 副詞的・目的 | John は Mary に会うために来た |

### 不定詞の主語と名詞の役割

*I have a book to read.* の目的語全体は *a book to read* です。ビューアが最初に表示する「不定詞の目的語」の木では、*read* の下に「意味上の主語 I」と「目的語 O の空所 ← a book」が出ます。
「不定詞の主語」に切り替えると、自動詞の *read* に対して本が読み手になります。`no-reading-book` は、この木が `Literal` を満たせないことを示します。
この読みでは所有者を読む人とします。文脈によって別の人が読む可能性は列挙しません。

| 名詞を修飾する不定詞 | 不定詞の主語 | 本を読む人 | 本の役割 |
|---|---|---|---|
| *I have a book to read.* | I | I | *read* の目的語 |
| *I have a book for him to read.* | him | him | *read* の目的語 |
| *I have a book to be read by John.* | a book | John | 受動の *be read* の主語 |

*for* の後ろは目的格です。*For him to leave is important.* も、主語の不定詞節の中では *him* を使います。
*For it to rain is important.* の天候の *it* と *For it to sleep ...* の指示的な *it* は下位述語の主語要求で区別します。
この *for* は [Tough 構文](#主語要求と空所) の *John is difficult for Mary to see.* でも使えます。

`head-object` は `NonSubject` の証拠を要求します。*a book for him to read it* では *it* が目的語を埋めており、この分析を作れません。
一方、*a teacher to read it* には *teacher* を *read* の主語とする `head-subject` の読みがあります。
同じ構造で *I have a book to read it.* を解析すると「本がそれを読む」という木だけが残ります。
この読みでは *read* の動作主の選択制限を満たせず、[no-literal-reader](test/Positive.agda) が `Literal` の不成立を示します。

### 読む目的と本を修飾する不定詞

ビューアの「目的と名詞修飾」で *Mary reads a book to learn.* を選び、*learn* の意味上の主語を比べてください。

| 候補 | どこに *to learn* が付くか | 学ぶ主体 |
|---|---|---|
| 目的の不定詞 | *reads a book* 全体。Mary が学ぶために本を読む | Mary |
| 不定詞の主語 | 目的語の名詞句の中で *a book* を修飾する | *a book* |

構文だけを調べると両方の木ができます。この断片で *learn* の主語には知覚や思考ができることを要求します。
[検査例](test/Positive.agda)の `literal-reader-learns` と `no-literal-book-learns` は、上の木では `Literal` が成立し、下の木では成立しないことを示します。ビューアは構文上の候補を両方残します。
隣の「目的を明示」で *Mary reads a book in order to learn.* に変えてみてください。この断片では *in order to learn* を名詞修飾に使わないので、Mary が学ぶという木だけが残ります。

*Mary reads to learn.* は SV、*Mary reads it to learn.* は SVO です。どちらも *to learn* を外して元の文型が残ります。
*Tom left his office to see Mary.* では *his office* が離れる場所、Mary に会うのは Tom です。
目的の不定詞を付ける前に主節の目的語を満たす分析なので、主節の目的語を空所にしたまま目的句を付ける形は未対応です。

### 準動詞の否定と目的句の位置

ビューアの同名の章で、まず *not* がどの動詞と同じ節に入っているかを見てください。

| 英文 | 否定がかかる部分 | 読み方 |
|---|---|---|
| *John tried not to leave.* | 不定詞節の *leave* | John は立ち去らないようにした |
| *John did not try to leave.* | 主節の *try* | John は立ち去ろうとしなかった |
| *John tried to not leave.* | 不定詞節の *leave* | 1行目と同じ否定の範囲。*to* の後に *not* がある |
| *John seems not to have left.* | *have left* | John は立ち去っていないようだ |
| *John minds his not leaving.* | 動名詞節の *leaving* | John は、彼が立ち去らないことを気にしている |

[準動詞の否定](https://dictionary.cambridge.org/us/grammar/british-grammar/negation-in-non-finite-clauses)のうち、
この断片では *not to* と *to not* を別々の語順として保存し、同じ意味表示にします。強調や文体の違いは扱いません。
`interpret` で比べると、1行目は *try* の内側に `negated-event` があり、2行目は主節の `Inflection` が `negative` です。
[検査例](test/Positive.agda)の `different-negations` はこの二つの表示が異なることを証明します。どちらの文からも、実際に John が立ち去ったかは判定しません。

一つの英文に両方の読みが残る例もあります。*The goal is not to leave.* では、ビューアの候補を切り替えてみてください。

- **不定詞節の否定**　*The goal is [not to leave].* 「立ち去らないことが目標だ」
- **主節の否定**　*The goal is not [to leave].* 「立ち去ることが目標というわけではない」

次は、否定された動作の主語を比べてみてください。

- *John told Mary not to examine herself.* では、*told* の目的語 Mary が *examine* の主語です。
- *It is difficult for Mary not to examine herself.* では、*for Mary* が主語を明示します。
- *John minds his not leaving.* では、所有格 *his* が動名詞の主語です。*him* を置く形も扱います。

[目的の不定詞](https://learnenglish.britishcouncil.org/free-resources/grammar/english-grammar-reference/infinitives)は、前に置いても主節の主語と結び付きます。
*John came home to see Mary.* と *To see Mary, John came home.* は、どちらも帰宅した人と Mary に会う人が John です。
同じ `purpose-of` の木に通常の平叙文と `initial-purpose` の二つの語順を指定でき、`purpose-placement` が両方の意味表示の一致を証明します。
*To learn, Mary reads a book.* の *To learn* は Mary が読む目的を表し、[文末に置いたとき](#読む目的と本を修飾する不定詞)にある名詞修飾の候補は出ません。

### 目的の不定詞と副詞節

ビューアの「目的の不定詞と副詞節」で、最初の2例の *see* の主語を比べてみてください。

| 英文 | *see* の主語 | 木で見るところ |
|---|---|---|
| *John left in order to see Mary.* | John | 「副詞的用法・目的」の破線の主語。主節の John を引き継ぐ |
| *John left so that Mary could see him.* | Mary | 「目的の副詞節」の主語 S。*could* はこの節の法助動詞 |
| *John left in order not to see Mary.* | John | *not* は *to see Mary* にかかる。立ち去ったことは肯定 |
| *John left so that Mary couldn't see him.* | Mary | 短縮形を展開すると目的節の *could not* が見える |

[目的の *in order to*](https://dictionary.cambridge.org/us/grammar/british-grammar/in-order-to) と [*so as to*](https://dictionary.cambridge.org/grammar/british-grammar/conjunctions-causes-reasons-results-and-purpose) は、ここでは同じ目的を表す形として扱います。
*In order not to see Mary, John left.* のように前に移しても主語の対応は変わりません。
*In order to examine herself, Mary called John.* の *herself* が指すのは、電話をかけた Mary です。

[*so that / in order that*](https://dictionary.cambridge.org/us/grammar/british-grammar/so-that) の後ろには主語と定形の述語が続きます。法助動詞はよく現れますが、必須にはしていません。
*I called him so that he could go to the party.* の *go* の主語は *he* です。*he* と *him* が同じ人かどうかは文脈に委ねます。
*so that* は結果も表せますが、今の木では目的の読みを示します。*that* の省略も今後の課題です。

[検査例](test/Positive.agda)では、次の区別を確認できます。

- `purpose-vp` は主節の動詞と目的句を結びます。`purpose-of` は短い *to* の略記です。`purpose-variants` は *in order* と *so as*、前置と後置を同時に変えても、この分析で意味表示が一致することを示します。
- 定形の目的節は `linked` で結びます。`so-that-roles` は *Mary could see him* の主語、法助動詞、目的語の対応を示します。目的節の主語を主節から補う規則はありません。
- *This book left in order not to sleep.* は構文木を作れますが、本が眠るという字義どおりの読みは否定の中でも `Literal` を満たせません。`odd-purpose-text` と `odd-purpose-fails` で別々に検査します。

### 組み合わせと限界

- `to-subject` は節全体を主語とし、`clause-property` が *fun / important / possible / easy / difficult / hard / dangerous* を、`equate-clauses` が不定詞節を補語に取ります。
  *To read this book is easy.* は[形式主語](#形式主語と形式目的語)を使って *It is easy to read this book.* とも表せます。
- *want / try* の不定詞を学習用の五文型では O と表示します。木には主語コントロールの関係を残します。
  *The goal is to ...* の補語には目標の内容を表す読みを与えます。*be to* の予定・義務などの読みは区別していません。
- 目的の不定詞を結ぶ `purpose-vp` は *come / go / arrive*、自動詞・他動詞の *leave / read* と[電話の *call*](#電話の相手と伝える相手)、方向を表す *come / go / run home* に付けられます。自動詞には `purpose` という略記もあります。*Who did John come to see?* では、会う人が John、会う相手が *who* です。
  この断片で目的句の中に目的語の空所を許すのは、文末に置いた短い *to* の形に限ります。文頭の目的句にはコンマが必要です。
  目的の不定詞を否定するときは *in order not to* か *so as not to* を使います。ほかの語順や、不定詞の理由・結果用法は未対応です。
- 不定詞の形は `to-form not-to simple-aspect`、動名詞の形は `ing-infl negative simple-ing` のように指定します。
  従来の `control-s-with` や `gerund-clause` などは肯定形の略記として使えます。原形不定詞の否定は対象外です。
- 新しい位置でも `aspect-chain` を使います。例えば *to have read* は完了、*to be reading* は進行、*to have been examined* は完了受動です。
  `make test-viewer` は単純・進行・完了・完了進行と能動・受動を11か所で組み合わせ、88件の語形と解析を検査します。
  *to have been being examined* のように使用頻度の低い形を含み、文脈ごとの自然さまでは検査しません。

## 主語要求と空所

`VP k g` の第1引数は主語要求、第2引数は残っている非主語の空所です。

| インデックス | 値 | 例 |
|---|---|---|
| `k : SubjectKind` | `referential`, `weather`, `extraposed`, `existential`, `eventive` | `john`, 天候の `it`, 外置の `anticipatory-it`, 存在文の `there`, 不定詞節・動名詞節や活動名 |
| `g : Gap` | `closed`, `direct-object`, `prep-object` | `leave`, `mention-gap`, `sit-on-gap` |

`closed` でも主語はまだ必要です。主語と非主語の要求を別々に扱うことで、受動形に前置詞の目的語の空所が残る分析も試せます。
`hospital is-difficult-to be-admitted-to-gap` はこの断片が許す分析であり、話者間の容認度の差はモデル化していません。

| 構文 | Agda の例 | 上位の述語と項の関係 |
|---|---|---|
| Subject Raising | `it seems-to rain` | 下位 VP の主語要求をそのまま共有 |
| Subject Control | `john tries-to leave` | John は試みる者であり、去る者でもある |
| Object Raising | `mary believes there to be-a-problem` | there は下位 VP の要求を満たし、believe から独立の役割を受けない |
| Object Control | `mary persuades john to leave` | John は説得の相手であり、去る者でもある |
| Tough | `john is-easy-to (object-gap persuadeNPV)` | John は説得される相手。説得する人は暗黙 |
| Tough | `john does (tough-with difficultA direct (for-subject mary) simple-aspect (object-gap seeV))` | Mary が見る側、John が見られる側 |
| Tough | `this-book is-hard-to (persuade john to read-gap)` | John が読む対象は this book |
| Degree | `this-problem is-too-difficult-to be-mentioned` | 主語読みと非主語空所読みを選べる |

`raise-s` は `VP k g → VP k g` の形で主語要求を引き継ぎます。
`raise-o` では目的語 `NP k` と下位の `VP k g` が同じ `k` を持ちます。
制御の場合は指示対象を持つ項を要求し、意味解釈で同じ個体を上位と下位の述語に渡します。

*John is easy to persuade.* は「ジョンは説得しやすい」という意味です。*Mary persuaded John.* の
*persuade* と同じ他動詞の用法で、*persuade ___* の目的語に John が対応します。
*Mary persuaded John to leave.* ではさらに John が *leave* の主語になります。
*It is easy to persuade John.* では不定詞節を外置し、*John* が *persuade* の直後に現れます。

### Tough 構文で見る人を明示する

*John is difficult for Mary to see.* は「メアリーにはジョンが見えにくい」という読みです。
ビューアの「Tough と for」で *see* の目的語の空所をたどると、主節の主語 *John* に戻ります。

| 英文 | *see* の主語 | *see* の目的語 |
|---|---|---|
| *John is difficult to see.* | 暗黙の人 | John |
| *John is difficult for Mary to see.* | Mary | John |
| *John is difficult for her to see.* | her が指す人 | John |

ここでは *for Mary* が不定詞の主語を指定する分析を採用しています。
*for she* とすると格が合いません。*John is difficult for Mary to see him.* では *him* が目的語を埋め、John に対応する空所が残りません。
*The chair is easy for Mary to sit on.* では *on* の後ろが空所です。*This book is too difficult for Mary to read.* の程度構文にも同じ仕組みを使います。
*It is difficult for Mary to see John.* でも、見るのは Mary、見られるのは John です。

### 形式主語と形式目的語

*It is difficult for Mary to read.* は「それを読むのはメアリーには難しい」と「読書はメアリーには難しい」の2通りに解析できます。
ビューアで「指示の it」と「形式主語」を切り替えると、*read* の目的語の空所があるかどうかを比べられます。末尾に *the book* を加えると形式主語の読みだけが残ります。

| 英文 | 主節の主語 | *read* の目的語 |
|---|---|---|
| *It is difficult for Mary to read.* | 指示代名詞の *It* | 空所に *It* の指すものが入る |
| *It is difficult for Mary to read.* | 形式主語の *It* | 自動詞のため目的語はない |
| *The book is difficult for Mary to read.* | *The book* | 空所に *the book* が入る |
| *It is difficult for Mary to read the book.* | 形式主語の *It* | 不定詞節の中の *the book* |
| *For Mary to read the book is difficult.* | 不定詞節全体 | 不定詞節の中の *the book* |

下の3文では、いずれも「メアリーがその本を読む」という行為を *difficult* が評価します。
[Positive.agda](test/Positive.agda) の `to-extraposition` は不定詞節を主語に置いた場合と外置した場合の意味表示の一致を、
`tough-extraposition` は Tough 構文の空所を埋めて外置の形にした場合の一致を証明します。情報の焦点や文体の違いは扱いません。

- **3種類の *it***　指示代名詞は `pro itP`、天候の *it* は `it`、外置の *it* は `anticipatory-it` です。*It is important for it to rain.* では、最初が形式主語、二つ目が天候の *it* です。
- **空所**　*Which book is it difficult for Mary to read?* では *Which book* が *read* の目的語に対応します。形式主語はこの空所を埋めません。
- **形容詞が取る節**　*It is clear (that) Mary reads the book.* の *clear* は定形節を取ります。「読むのが難しい」という読みの *difficult* は不定詞節を取るので、*It is difficult that Mary reads the book.* はこの断片では解析できません。*It is difficult to believe that Mary reads the book.* なら、難しいのは信じることで、*that* 節は *believe* の内容です。

**形式目的語**を使える動詞として *find* と *make* を登録しています。*Mary finds it easy to read the book.* で Mary が簡単だと感じるのは、本を読むことです。*Mary made it clear that John left.* では、Mary が明らかにした内容を *that* 節が表します。

ビューアの「it の2つの読み」で *I found it difficult to leave.* の候補を切り替えられます。

| *it* の読み | *leave* の使い方 | 訳の例 |
|---|---|---|
| 形式目的語 | 自動詞。*to leave* 全体が真目的語 | 立ち去るのは難しいと感じた。 |
| 場所を指す代名詞 | 他動詞。*leave* の目的語の空所が *it* に対応 | そこを離れるのは難しいと感じた。 |

この断片では *find* で判断する人を不定詞の暗黙の主語とします。*make* では一般の人を想定します。
*for* で主語を明示するとそちらを優先するので、*Mary finds it easy to examine herself.* と *Mary finds it easy for John to examine himself.* で再帰代名詞の形が変わります。

### Tough と Degree の最小対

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
[Syntax](src/English/Syntax.agda) の `Dependency` でこの部分を共有し、この対比では直接疑問文でだけ助動詞を主語の前に出します。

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

`English.Syntax` の `NP` は関係節を含む名詞句を表し、`English.Linearize` の `np-form` が名詞句全体を生成します。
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
代表個体は *who* で `personE`、*what* で物理的な物を表す `thingE`、*which* で主要部の名詞から決めます。疑問文や関係節では答えの集合や限定詞の作用域は計算しません。
*Which book sleeps?* と *The book that sleeps is old.* は構文を復元できますが、どちらも `Literal` が成立しません。

### 所有格と前置詞を伴う疑問句

*Which book did Mary read?* を *Whose book did Mary read?* に変えてみます。
どちらの文でも *read* の目的語は本を表します。*which* ではどの本かを、*whose* では誰の本かを尋ねています。
ビューアの「疑問文・間接疑問文」で「所有格・目的語」を選ぶと、*read* の後ろに `← whose book` が現れます。

| 例 | 節の中での役割 |
|---|---|
| *Whose brothers live here?* | *whose brothers* が主語。複数の *brothers* に合わせて *live* |
| *Whose old books did Mary read?* | *whose old books* 全体が *read* の目的語。*old* は *books* を修飾する |
| *I know whose book Mary read.* | 間接疑問文でも *whose book* は目的語。*Mary read* の語順になる |
| *The man whose book Mary read is a teacher.* | [関係詞の *whose*](https://dictionary.cambridge.org/grammar/british-grammar/pronouns-relative) が *the man* を受け、*whose book* が *read* の目的語になる |
| *John, whose book Mary read, lives here.* | *whose* の指す人は John。コンマで補足の範囲を示す |

この断片では [*whose* の用法](https://dictionary.cambridge.org/grammar/british-grammar/interrogative-pronouns)のうち、可算名詞を伴う形を扱います。形容詞を一つ挟めます。
*Whose is this?* のように単独で使う形と、不可算名詞を伴う形は未対応です。
意味表示では `nominal-link` で本と持ち主、兄弟とその家族などの関係を記録します。所有や親族関係の種類までは決めません。
*Whose book sleeps?* の主語の中心は本なので、木を作れても `Literal` は成立しません。

次に *Mary talked to John.* の話し相手を尋ねます。この文法では次の3文をいずれも SV ＋ 前置詞句と分析します。

| 疑問文 | 動詞の後ろに戻す部分 |
|---|---|
| *To whom did Mary talk?* | *talk* の後ろに *to whom* 全体 |
| *Who did Mary talk to?* | 残った *to* の後ろに *who* |
| *Whom did Mary talk to?* | 残った *to* の後ろに *whom* |

前置詞を疑問代名詞と一緒に前に出すときは、[*who* と *whom* の使い分け](https://dictionary.cambridge.org/grammar/british-grammar/who-whom)のうち改まった語法を採用し、*to whom* の形だけを受け付けます。
`*To whom did Mary talk to?` は *to* が重複するため、末尾の *to* で解析が止まります。
*Whom did John see?* のように動詞の目的語にも使えます。主語には *who* を使います。
*To whose brother did Mary talk?* では *to* の目的語が *whose brother* です。
*On the roof of which house did John stand?* では *which house* が *of* の目的語で、先頭の *on* から *house* までが一緒に前に出ています。

`WhBody` は直接疑問文の `wh-query`、間接疑問文の `wh-complement`、引用の `quote-query` で共有します。
従来の `wh`、`wh-clause`、`quote-wh` も Agda のパターンとして使えます。
`whom-site` は主語以外の空所を要求します。`pp-site` の前置詞は動詞の語彙情報から決まり、同じ節内で前置する形を扱います。
[検査例](test/Positive.agda)の `same-prep-question` は動詞に直接結び付く前置詞を前に出しても残しても意味表示が一致することを、
`same-objective-question` は同じ空所に対応する *who* と *whom* の意味表示が一致することを示します。

### 制限用法の関係詞と省略

関係節内で先行詞がどの役割を持つかを調べます。次の ∅ は発音しない箇所で、入力には何も書きません。

| 関係節内の役割 | 使える形 | 空所を埋めたときの対応 |
|---|---|---|
| 主語 | the student **who / that** reads this book | The student reads this book. |
| 主語 | the book **which / that** is old | The book is old. |
| 動詞の目的語 | the book **which / that / ∅** Mary read | Mary read the book. |
| 前置詞の目的語 | the teacher **who / whom / that / ∅** John talked to | John talked to the teacher. |

*The book Mary read is old.* では関係節内の主語が Mary で、主節の主語が *the book Mary read* です。
一方、*the student who reads this book* から *who* を省くと、*the student reads this book* は独立した文として読めますが、この名詞句の読みは失われます。
`contact` は節内の主語と非主語の空所を要求します。[空所のない VP](test/negative/ContactClosed.agda) は型検査で失敗します。

`relativized theD plain bookN past-simple (marked whichR mary-read)` の末尾を
`(contact direct mary read-gap)` に替えると、目的格の関係詞を省けます。
従来の `relative` は `marked thatR` を使う略記です。`same-relative-body` は同じ非主語の空所について関係詞の有無で意味表示が変わらないことを示します。

この断片では先行詞の名詞によって *who* は人、*which* は人以外、*that* は両方に使い分けます。
[book に who を結び付ける項](test/negative/WhoBook.agda)は型検査で失敗します。
動物を人のように扱う読みなどは区別せず、*deer* は人以外に分類します。目的格でも口語の *who* を許しています。

### 非制限用法と先行詞

| 入力 | この断片での読み |
|---|---|
| *The students who read the book passed.* | 本を読む、または読んだ学生に絞って、合格したと述べる。他の学生の合否は分からない。 |
| *The students, who read the book, passed.* | 話題の学生たちが合格した。その学生たちについて、本を読む、または読んだと補足する。 |

どちらの入力でも、複数主語の現在形と過去形で *read* の綴りが同じなので候補は2件です。
`RelativeUse` で制限用法と非制限用法を区別し、意味表示でも `restricted` と `supplemental` を分けています。
ここで検査するのは情報をどこに結び付けるかです。実際の学生の集合や合否までは計算しません。

*John, whom Mary knows, lives here.* では *Mary knows John* の目的語に *whom* が対応します。
文中では補足をコンマで囲み、*Mary saw John, who lives here.* のような文末では閉じるコンマを付けません。
この断片では書き言葉の[非制限用法の規則](https://dictionary.cambridge.org/us/grammar/british-grammar/defining-and-non-defining)を採用し、
[that を使う項](test/negative/SupplementThat.agda)と[目的格を省く項](test/negative/SupplementZero.agda)を型で排除します。

*John left, which surprised Mary.* の *which* は「John が去ったこと」を受けます。
*Mary saw the book, which surprised John.* では「本が John を驚かせた」と「Mary がその本を見たことが John を驚かせた」の2件です。
ビューアでは *the book* の下に関係節が付く木と、主節に補足が続く木を比較できます。

次の形は制限・非制限の両方で扱います。

- *the man whose brother lives here* では *whose brother* が節内の主語です。動詞の数は *brother* に合わせます。
- *the house where John lives* と *the day when Mary arrived* では、関係副詞が場所と時を表します。
  *The house when John lives is old.* にも構文木はできますが、家を時として扱う読みは `Literal` が排除します。

### 補語になる that と省略

*He is not the man (that) he was.* では「彼は以前の彼とは違う」という読みを扱います。
右ペインの「関係詞」で「補語になる that」と「補語の that を省略」を比べてみてください。
下の表の空欄はどれも *the man* に対応します。

| 制限用法 | 空欄の役割 | この読みでの省略 |
|---|---|---|
| *the man that ___ saw him* | 主語 S | 不可 |
| *the man (that) he saw ___* | 動詞の目的語 O | 可 |
| *the man (that) he was ___* | be の主格補語 C | 可 |

`predicative` は関係節内の主語を取り、be に続く名詞句補語を先行詞と結び付けます。
*he was happy* のように補語があると、この空所は作れません。*the news that Mary arrived* のように空所のない節を選ぶ名詞は[内容節](#同格と名詞の内容節)で扱います。
過去と現在で人の性質がどう変わったかは意味表示の対象外です。

### 前置詞句と関係節のまとまり

*I talked to the sister of the teacher who lives here.* の *who* は誰でしょうか。
*here* が「住んでいる場所」を示す場合にも、次の2通りがあります。

```text
to [the sister [of [the teacher [who lives here]]]]   先生がここに住んでいる
to [[the sister [of the teacher]] [who lives here]]   姉妹の一人がここに住んでいる
```

さらに *here* が「話した場所」を表す木がそれぞれにあるため、解析結果は計4件です。
候補の見出しに関係節と *here* の修飾先を示します。
*sister* を *sisters* に替えると、*who live* は姉妹、*who lives* は先生に絞られます。どちらも *here* の位置について2件残ります。

関係節内から前置詞句を移す場合は、何がひとまとまりで移るかを比べます。

| 元の節 | 前置した句がある形 | 前置詞を残す形 |
|---|---|---|
| *John lives in the house.* | the house **in which** John lives | the house **(that)** John lives **in** |
| *Mary talked to the man.* | the man **to whom** Mary talked | the man **(whom)** Mary talked **to** |
| *John stood on the roof of the house.* | the house **on the roof of which** John stood | この長さの句での残置は未対応 |

[前置詞の直後の関係詞](https://dictionary.cambridge.org/us/grammar/british-grammar/relative-pronouns)には、人なら *whom*、人以外なら *which* を使います。
前置した場合は *that* と省略を許さず、末尾に同じ前置詞を重ねた入力も退けます。
`same-house` は *in which John lives* と *John lives in* の意味表示が一致することを、
`same-roof` は関係節内で John が立った場所が元の節と同じく家の屋根になることを検査します。

### 複合関係詞と譲歩節

*Whoever Mary sees wins.* をビューアに入力してみましょう。主節を読むと「誰が勝つのか」、節の中を読むと「Mary は誰を見るのか」が分かります。

```text
平叙文・SV
├─ 主語 S・自由関係節・SVO
│  ├─ 複合関係詞・節内の目的語　Whoever
│  ├─ 主語 S　Mary
│  └─ 動詞句 VP
│     ├─ 動詞 V　sees
│     └─ 目的語 O の空所　← whoever
└─ 動詞句 VP
   └─ 動詞 V　wins
```

**自由関係節**　*whoever Mary sees* は「Mary が見る人は誰でも」という名詞句です。
先行詞を含む節全体の働きと、複合関係詞が節の中で果たす働きは別々に決まります。

| 英文 | 節全体が入る位置 | 節内での役割 |
|---|---|---|
| *Whoever comes first wins.* | *wins* の主語 | *comes* の主語 |
| *Whoever Mary sees wins.* | *wins* の主語 | *sees* の目的語 |
| *I thank whoever wins.* | *thank* の目的語 | *wins* の主語 |
| *I will read whatever you recommend.* | *read* の目的語 | *recommend* の目的語 |
| *Whoever John talks to wins.* | *wins* の主語 | 前置詞 *to* の目的語 |

*I will read whichever book you choose.* では *whichever book* がひとまとまりです。
*Whichever books Mary chooses are red.* では *chooses* は Mary、*are* は複数の *books* に合わせます。
*whatever you recommend* と *whichever book you choose* は、*you* の単数・複数でそれぞれ2件の候補が残ります。

**譲歩節**　*Whatever happens, I will stay.* と *No matter what happens, I will stay.* はどちらも「何が起きても、私は残る」。
主節の *I will stay* はそれだけで成立します。*no matter what* は譲歩節を導くため、上の *read* の目的語を作る *whatever* とは交換できません。

*However difficult a problem he faces, he never gives up.* では「どんなに難しい問題に直面しても、彼は決して諦めない」となります。
*however difficult* が冠詞の前に出ており、*he faces a difficult problem* の目的語に対応する位置を矢印で確認できます。
*No matter how difficult a problem he faces, he never gives up.* も同じ語順です。

| 副詞節 | 時・場所・様態の読み | 譲歩の読み |
|---|---|---|
| *whenever Mary leaves* | Mary が立ち去るたびに | Mary がいつ立ち去っても |
| *wherever he goes* | 彼の行く所ならどこでも | 彼がどこへ行っても |
| *however she reads* | 彼女の読むやり方で | 彼女がどう読んでも |

この断片では同じ構文木に両方の意味の候補を持たせます。*no matter when / where / how* では譲歩の読みだけを残します。
語の用法は Cambridge の [wh 語と -ever](https://dictionary.cambridge.org/us/grammar/british-grammar/however-whatever-whichever-whenever-wherever-whoever) と [no matter](https://dictionary.cambridge.org/grammar/british-grammar/no-matter) を参照してください。

**検査と範囲**　`free-relative` は [Dependency](src/English/Syntax.agda) を節の中で完結させ、名詞句として外側に渡します。
[Positive.agda](test/Positive.agda) の `selection-roles` は、選ぶ対象と読む対象が同じになることを示します。
`same-concession` は譲歩を表す名詞型の2形式が同じ意味表示になることを示します。個々の候補を列挙して全称量化の真偽を計算するところまでは扱いません。

- *whichever* は可算名詞を伴う形を扱います。*whichever* 単独、*whomever*、*whatever* ＋名詞は未対応です。
- 文頭の譲歩節・副詞節の後にはコンマを置きます。主節の後ろでは *I will stay, whatever happens.* のようにコンマで区切ります。
  時・場所・様態の節は *John sleeps whenever Mary leaves.* のようにコンマなしでもつながります。これは解析対象を決めるための表記上の約束です。

### 長距離依存と関係節の島

この断片では、平叙の *that* 節や不定詞にある非主語の空所を上位の述語に渡せます。
*Which book did John say that Mary read?* では、倒置は主節だけで起こり、*read* の主語は Mary のままです。
*Which book did Mary persuade John to read?* では、読むのは説得される John です。

関係節は内部で一つの依存を完結させ、外側に空所を渡さない「島」として扱います。
*John thanked the person that examined this book.* と *Which book did the person examine?* は往復できますが、
`*Which book did John thank the person that examined?` には候補がありません。
[主語関係節の中に別の空所を残す項](test/negative/RelativeEscape.agda)も型検査に失敗します。

これらはこの断片で採用した判断です。例えば *Which book did Mary enjoy reading?* は
*enjoy* と主語を共有する[動名詞補文](#動名詞と分詞の見分け方)を通る読みを許しています。
関係節からの取り出しで話者・文脈によって容認度が揺れる場合は区別しません。
島一般の理論や、英語で可能な全分析を証明したわけではありません。

## 疑問副詞と数量の疑問文

ビューアの「疑問文・間接疑問文」で、*where* の直後に何が来るかを比べられます。

| 英文 | 語順と役割 |
|---|---|
| *Where **does John live**?* | 場所を直接尋ねる。*does* が主語の前に出て、*live* は原形 |
| *I know where **John lives**.* | *where* 以下の間接疑問文全体が *know* の目的語。*lives* が John に一致する |
| *Does Mary know where **John lives**?* | 倒置するのは主節だけ。尋ねているのは Mary が知っているかどうか |
| *The house where **John lives** is old.* | [関係副詞](#wh-疑問文と関係節)の *where* 以下が先行詞 *house* を説明する |

[疑問詞を使う疑問文](https://dictionary.cambridge.org/us/grammar/british-grammar/wh-questions)のうち、ここで扱う疑問副詞には別に主語が必要です。
*Where did Mary read the book?* では、*Mary* と *the book* がそれぞれ *read* の主語と目的語の位置を満たします。
[構文木](src/English/Syntax.agda) の `adverb-site` は、目的語などの空所が残っていない動詞句を取ります。
*Where is John?* や *How is Mary?* には、場所や状態を表す補語を尋ねる `be-site` を使います。この場合は五文型のラベルを付けません。

| 尋ねる内容 | 直接疑問文 | 間接疑問文を含む文 |
|---|---|---|
| 時点 | *When did Mary arrive?* | *I know when Mary arrived.* |
| 理由 | *Why did John leave?* | *I wonder why John left.* |
| 動作の仕方 | *How does Mary read this book?* | *I know how Mary reads this book.* |
| 期間 | *How long did John walk?* | *I know how long John walked.* |
| 距離 | *How far did John walk?* | *I know how far John walked.* |

*How does she read?* は読み方を、[*How carefully does she read?*](#感嘆文と程度を尋ねる疑問文) は注意深さの程度を尋ねます。
*How long* の答えには *three hours*、[*How far*](https://dictionary.cambridge.org/grammar/british-grammar/far-or-a-long-way) の答えには *three miles* が考えられます。
この断片で移動距離を尋ねられるのは、[距離の数量句](#副詞的目的格と数量句)を取れる *walk / run / come / go* です。
*How long did John sleep?* は解析でき、*How far did John sleep?* は距離の条件で止まります。
同じ節で *How long* と *three hours* のように問いと答えを重ねる読みも除いています。

[テスト](test/Positive.agda) の `same-adverb-content` は、どの `AdverbBody` でも直接疑問と間接疑問が同じ問いの内容を持つことを示します。
*How long did this book sleep?* は統語上の木を作れますが、睡眠の主語についての制約により `Literal` が成立しません。
*When did Mary say that John left?* では、Mary が発言した時を尋ねる読みを返します。John が立ち去った時を尋ねる読みは、補文を越えて修飾先を探す必要があるため未対応です。
物の長さを尋ねる *How long is the river?* は今後の課題です。

## 個数と量の疑問句

*How many books does Mary read?* の *books* は複数形ですが、*does* は単数の主語 *Mary* に合わせます。
*How many boys examine themselves?* では *how many boys* 全体が主語です。複数形に合わせて *examine* と *themselves* を使います。

| 疑問句の役割 | 直接疑問 | 間接疑問 |
|---|---|---|
| 目的語・個数 | *How many books did Mary read?* | *I know how many books Mary read.* |
| 目的語・量 | *How much water did Mary drink?* | *I know how much water Mary drank.* |
| 主語・人数 | *How many boys examine themselves?* | *I know how many boys examine themselves.* |
| 主語・量 | *How much water is here?* | *I know how much water is here.* |

[可算名詞の複数形には *many*、不可算名詞には *much*](https://dictionary.cambridge.org/grammar/british-grammar/much-many-a-lot-of-lots-of-quantifiers) を使います。
この断片では *book* を可算、*water* を不可算として登録しています。*how many book*、*how much books*、*how many water* はこの条件で止まります。
*how many old books* のように形容詞を挟めます。前置詞の目的語にすると、*To how many students did John talk?* と *How many students did John talk to?* の両方を組み立てられます。

構文木では `how-many plain bookN` や `how-much plain waterN` が一つの `WhNominal` です。
`wh-site` の `subject-site` は主語をこの句で満たし、`object-site` は別に主語を取り、動詞句の空所にこの句を対応させます。
表の *water* を目的語にした例では、直接疑問の *did* が過去を表し、*drink* は原形です。間接疑問では *Mary drank* の語順で動詞が過去を表します。
ビューアで *How much water are here?* を試すと、単数の主語に合わせて *is* を使うというヒントが出ます。*How many books do Mary read?* では、*Mary* と主語の前にある助動詞の一致を確認するよう案内します。

[テスト](test/Positive.agda) の `amount-content` では、問いの内容が `quantity-inquiry waterN (two drinkV maryE waterE)` になります。
これは何の量を尋ねているかを記録する表現です。量そのものは計算しません。
*How many books did Mary drink?* にも構文木がありますが、この断片では *drink* の目的語に飲めるものを要求するので、文字どおりの読みは成立しません。
名詞を省いた *How many?*、*how many of them*、値段を尋ねる *How much is this book?* は未対応です。

## 間接疑問文

*Which book did Mary read?* と *John knows which book Mary read.* は、同じ目的語の空所を持ちます。
埋め込み節では *which book* を節頭に置き、その後は「主語＋動詞」の語順を保ちます。
主節を疑問文に変えた場合も、埋め込み節の時制と語順は変わりません。

```agda
open import Agda.Builtin.List using ([]; _∷_)
open import English.DSL
open import English.Linearize
open import English.Parse

s : Sentence
s = john does (wh-clause knowV (which singular plain bookN)
  (infl past positive no-modal simple-aspect) (object-site direct mary read-gap))

form : ClauseForm s
form = question (clause (infl present positive no-modal simple-aspect))

generated : linearize s form ≡ "Does John know which book Mary read?"
generated = refl

parsed : parse (linearize s form) ≡ analyses (analysis s form ∷ [])
parsed = refl

no-double-inversion : known-rejection (parse "Does John know which book did Mary read?") ≡ true
no-double-inversion = refl
```

| 例 | 構文木での扱い |
|---|---|
| *I wonder whether he will come.* / *I wonder if he will come.* | `polar-clause` は主語と補語がそろった節を要求する。疑問の `ifQ` と条件の `ifC` は別の位置に現れる |
| *Mary knew who comes.* | `wh-clause` の `subject-site` では *who* が埋め込み節の主語になる |
| *Does John know what Mary did not read?* | 埋め込み節の *did* は否定のために現れ、Mary の後に残る |
| *John wonders which chair Mary sat on.* | `object-site prep` は前置詞 *on* の目的語を問う |
| *John knows which book I read.* | *I read* の現在・過去に対応する2件の解析が残る |

*know* には平叙の *that* 節を選ぶ `know-thatV` と疑問節を選ぶ `knowV` があります。
*Does John know which book Mary read?* は本を特定できるかをジョンについて尋ねる Yes/No 疑問文です。
*Which book does John know that Mary read?* では、発話者が本の名前を尋ねています。
*which book* は主節の先頭にあり、*that* 節内の *read* の目的語に対応します。
接続詞 *that* を省略した *Which book does John know Mary read?* も同じ意味表示になります。

ここで省略するのは平叙補文を導く接続詞です。*John knows Mary read this book.* のように空所がない場合も省略できます。
`declarative-clause` は接続詞があれば `thatC`、なければ `zeroC` を記録します。`that-clause` は `thatC` を使う略記です。
対象は登録済みの *think / say / know / believe* と *tell ＋ 人* の動詞補文です。*The book John knows Mary read is old.* では、
*book* の後ろの関係詞と *knows* の後ろの接続詞が両方省略されています。

ここでは *wonder* を疑問を抱く語義、*think* を平叙の *that* 節を取る語義に限っています。
この仮定では `*John wonders that Mary left.` と `*John thinks whether Mary left.` に候補はありません。
[WonderThat](test/negative/WonderThat.agda) と [ThinkQuestion](test/negative/ThinkQuestion.agda) は構文木の型でもこの制約を検査します。

この断片では間接疑問文を島として扱います。内部の wh 句が束縛した空所の再利用や、
*whether* 節からの取り出しは許しません。実際の容認度が構文や話者によって揺れる場合も一律に扱います。
意味表示 `inquiry` は上位の述語・経験者・下位節の活用と問いの内容を保持し、*if* と *whether* の違いを捨てます。
[Positive.agda](test/Positive.agda) の `same-wh-content` は直接疑問文と埋め込み疑問文の問いの内容が一致することを示します。
*know* の事実性や問いに対する答えの集合、節を越える量化の作用域は扱いません。

## 命令文と否定命令

ビューアの「命令文と否定命令」で *Leave.* を選ぶと、聞き手が一人の場合と複数の場合を切り替えられます。
どちらも主語に当たる *you* を破線で示します。*Examine yourself.* と *Examine yourselves.* では再帰代名詞の形から数が決まり、候補はそれぞれ1件です。

| 英文 | 木で確かめること |
|---|---|
| *Leave.* | 発音されない主語と原形の *leave* で SV |
| *Don't leave.* | 展開すると *Do not leave.*。否定しているのは立ち去ること |
| *Please be careful.* | 文頭の *Please* の後ろに原形の *be*。*careful* は聞き手について述べる補語 |
| *Don't be late!* | *be* の前にも *do not* が入る。感嘆符を付けても命令文 |
| *Tell Mary not to leave.* | *tell* の主語は聞き手。*leave* の意味上の主語は Mary。*not* は不定詞節の中にある |

**引用するときと、内容を伝えるとき**　次の2文では、どちらも自分自身を診察しないように言われたのは John です。

- *Mary told John, "Don't examine yourself."*　引用の中では John が聞き手なので、二人称の *yourself* を使います。
- *Mary told John not to examine himself.*　*John* は *told* の目的語で、*examine* の意味上の主語でもあります。ここでは三人称の *himself* を使います。

[命令文の語順](https://dictionary.cambridge.org/us/grammar/british-grammar/imperative-clauses-be-quiet)と[間接話法での命令の伝え方](https://dictionary.cambridge.org/uk/grammar/british-grammar/indirect-speech-reporting-questions)のうち、次の範囲をモデル化しています。

- 単独の `imperative` と引用内の `quote-directive` で `Command` を共有します。`issue` が単独の命令文の終止符を選びます。発話の種類は `imperative-force` に残し、平叙文の時制を補いません。
- 引用では、伝達節が明示した聞き手を命令の相手とする読みを採用します。`quote-agreement` が聞き手と省略された *you* の数の一致を検査します。[検査例](test/Positive.agda)の `quoted-prohibition-content` と `reported-prohibition-content` では、引用と間接話法の両方で John が立ち去ることだけが否定されます。
- *Do not examine yourself.* は構文木を作れます。文脈で聞き手を本と仮定すると、否定の中でも *examine* の主語の選択制限が残るため `Literal` が成立しません。
- *Please* は文頭で扱います。聞き手を主語として発音する命令、強調の *Do leave.*、*Let's ...*、文末の *please* は未対応です。命令と依頼の語調や、実際に聞き手が従ったかは判定しません。

## 直接話法と間接話法

*Mary said, "I am happy."* の *I* は Mary です。*Mary said (that) she was happy.* の *she* が Mary を指すかは文脈で決まります。
[検査例](test/Positive.agda) の `said-speaker` は任意の外側の文脈で前者の解釈を証明し、`said-reference` は `ρ sheP ≡ maryE` を仮定して後者の解釈を証明します。

| 元の発言を引用する | 内容を伝える例 | 木で比べる位置 |
|---|---|---|
| *Mary said, "I am happy."* | *Mary said she was happy.* | 引用内の一人称と補文の主語。補文の *that* は省略可能 |
| *Mary asked, "Did John leave?"* | *Mary asked whether John had left.* | 引用内では *Did* が主語の前。*whether / if* の後では主語が先 |
| *Mary asked, "Which book did John read?"* | *Mary asked which book John had read.* | *which book* が指す空所はどちらも *read* の目的語 |
| *Mary told John, "Leave."* | *Mary told John to leave.* | 命令を受けた John が *leave* の意味上の主語 |
| *Mary told John, "Don't leave."* | *Mary told John not to leave.* | 引用内の *do not* と間接話法の *not to* |
| *Mary asked John, "Please leave!"* | *Mary asked John to leave.* | *ask* は依頼を表すときも目的語を取れる |

**引用の境界**　ビューアでは「発話者と聞き手」で *Mary said to John, "I see you."* を試せます。
伝達節の Mary と John を、引用内の *I* と *you* の下に表示します。*you* の数に応じて木は2件です。
[Semantics](src/English/Semantics.agda) の `quote-context` が引用の中だけ一人称単数と二人称の指示を切り替えます。
聞き手の記載がない場合は `nothing` を残し、引用中の *you* の解釈を与えた文脈に委ねます。
引用内の疑問詞は引用内で空所と対応し、[未充足の目的語を引用の外に残す木](test/negative/QuoteGap.agda)は作れません。

**時制の一致**　*Mary said that she was happy.* の *was* には、元の現在形が過去形になった読みと、元から過去形だった読みがあります。
報告時にも内容が成り立つなら *Mary said that she is happy.* のように現在形を保てます。
[Speech](src/English/Speech.agda) の `sources` は単純現在・単純過去の伝達節について、元の発言の時制や助動詞の候補を返します。
例えば *had left* に対しては現在完了、単純過去、過去完了、*would* に対しては *will* と *would* を候補にします。
これらは同じ構文木につける解釈の候補です。報告内容の真偽や実際の発言は特定しません。

**場所と時**　*Mary said, “I’m here now.”* の *here* と *now* の基準は発話の場所と時です。
*Mary said to John, "I see you here now."* のように、両方が動詞句を修飾する形も試せます。
別の場所で後から伝えるとき、*Mary said that she was there then.* と言えます。
場所と時の基準を独立に変える例を `same-site-later` で検査しています。ビューアの「then の修飾先」では、*then* が *said* に付く「報告の時」と *was there* に付く「内容の時」を切り替えられます。

ここでは伝達節を先に置き、コンマ、空白、直線または曲線の二重引用符で囲んだ一文を続けます。ピリオドや疑問符は閉じ引用符の内側です。
*Mary asked, "Where does John live?"* と *Mary asked where John lived.* では、引用内の倒置と間接疑問文の語順を比べられます。
引用するのは平叙文、Yes/No 疑問文、名詞句、[前置詞句](#所有格と前置詞を伴う疑問句)や[疑問副詞](#疑問副詞と数量の疑問文)を使う wh 疑問文、[肯定・否定の命令と依頼](#命令文と否定命令)です。引用を先に置く形、引用の入れ子、単一引用符は未対応です。
間接疑問文は *asked whether …* や *asked which book …* を扱い、*asked John whether …* のように聞き手も明示する形は今後の課題です。
英語での表記や時制の選択については Cambridge の [話法と句読法](https://dictionary.cambridge.org/grammar/british-grammar/reported-speech-reporting-verbs)と[間接話法](https://dictionary.cambridge.org/grammar/british-grammar/reported-speech-indirect-speech)を参照してください。

### 電話の相手と伝える相手

ビューアの「電話・SV」「電話・SVO」で、*called* の直後の *him* を出し入れしてみてください。

```text
I called to tell him that I couldn't go to the party.
I called him to tell him that I couldn't go to the party.
```

| 主節 | 電話をかけた相手 | 伝える相手 | *tell* の意味上の主語 |
|---|---|---|---|
| *I called*（SV） | 未指定 | *him* | *I* |
| *I called him*（SVO） | 最初の *him* | 二つ目の *him* | *I* |
| *I called Mary*（SVO） | Mary | *him* | *I* |

最初の文で、電話の相手を *him* と補う根拠はありません。自動詞の *call* だけで主節が成立するので、目的語の空所もありません。
どの文でも *to tell …* は電話をかけた目的を表す付加詞です。*tell* の後に受け手と伝える内容が続き、*couldn't* は内容の節にある *could not* です。
対して *I told him to go.* で *go* の意味上の主語は *him* です。こちらは *tell* が選ぶ不定詞の補文で、目的語コントロールを使います。

二つの *him* は同じ人と読むのが自然でも、統語上は別々の位置です。
`meaning-with-purpose ρ σ` は主節と目的の不定詞節に別の文脈を与えます。`different-listeners` は同じ解析木に John と Ben を割り当てた例で、`same-context` は同じ文脈なら通常の意味表示と一致することを示します。
一般の代名詞を出現ごとに自動で解決する機能はありません。

命名の *They call him Ben.* は SVOC です。*They call this water.* では *this* と *water* を別々に取る命名の木と、*this water* を一つの目的語とする電話の木ができます。
`no-phone-water` は電話の相手に有生性を求めるこの断片の `Literal` で後者を排除します。

## 修飾と比較

### 副詞的目的格と数量句

*Mary reads a book every day.* で「何を読むのか」に答えるのは *a book*、「どのくらいの頻度で読むのか」に答えるのは *every day* です。
このように前置詞を伴わずに動詞句を修飾する名詞句を、ここでは **副詞的目的格** と呼びます。後ろに名詞句が二つ並んでも、この文は SVO です。

```text
Mary reads [a book]     [every day].
           目的語 O      頻度

[Which book] does Mary read ___ [every day]?
    └────────────────────────┘   頻度
              目的語 O の空所
```

*Which book* を文頭に出すと、*read* の直後に目的語の空所が残ります。
`recurring`（頻度）と `lasting`（期間）は元の動詞句の主語要求と空所を保ちます。目的語が必要な *examine* に期間だけを続けた *Mary examines three hours.* は、この断片では解析できません。

| 例文 | 木で確認する点 | 文型 |
|---|---|---|
| *John slept three hours.* | *three hours* が睡眠の期間を表す | SV |
| *John slept for three hours.* | *three hours* は前置詞 *for* の目的語。前置詞句全体で期間を表す | SV |
| *John walked three miles.* | *three miles* が移動した距離を表す | SV |
| *The book costs ten dollars.* | 価格を表す *cost* が金額を要求する | SVO |
| *The river is ten meters wide.* | *ten meters* が *wide* を修飾し、全体が C になる | SVC |
| *John is two meters taller than Mary is.* | *two meters* が比較の基準との差を表す | SVC |

**同じ表面形の二つの読み**　ビューアの「every day の役割」で *Mary reads every day.* を試せます。
日常的な「メアリーは毎日読書する」という読みでは、*read* は自動詞、*every day* は頻度を表す修飾語です。
もう一つの木では *read* は他動詞で、*every day* が読む対象になります。この断片では *read* と *hear* の対象を物理的な実体か情報とし、日をどちらにも分類しないので、後者は `Literal` を満たしません。
[正例と反例](test/Positive.agda)の `day-readings`、`daily-activity`、`no-literal-day-object` でこの違いを検査します。

**分析上の選択**　期間については *for* の有無を構文木に残し、意味表示では同じ `duration-of` に写します（`same-duration`）。
価格の *cost* は金額を必須とする語彙項目を設けました。五文型の表示ではこの数量補語を O（`measure-O`）に分類します。一般の他動詞から作る受動態や目的語の空所には対応していません。
実際の英語での長さと形容詞の組み合わせは Cambridge の [Measurements](https://dictionary.cambridge.org/us/grammar/british-grammar/measurements) も参照してください。

**範囲**　数詞は英単語の *one* から *ten* までです。*one hour* と *three hours* のように単位の単複を決めます。
`Measure` の型で時間（*hour / day / year*）、長さ（*mile / meter*）、金額（*dollar*）を区別します。時間は *every* に続く間隔や期間、年齢と年齢差に使います。
距離は *walk / run / come / go*、長さを使う形容詞は *wide / tall* とその比較級に対応します。
`parse-measure` は *three hours* だけでも数量句を返します。数字表記、*an hour* のような不定冠詞による数量修飾、単位換算、一般の数詞付き名詞句は未対応です。

### 分詞による名詞修飾

*The boy reading a book is John.* では、*reading a book* をいったん外すと *The boy is John.* が残ります。
ビューアの「現在分詞の後置修飾」を開き、主語の枝を折りたたむと、主節の *is* と補語 *John* を確認できます。

| 英文 | 主節 | *reading* の働き |
|---|---|---|
| *The boy is reading a book.* | SVO | *is reading* が進行形の述語 |
| *The boy reading a book is John.* | SVC | *reading a book* が *boy* の後置修飾 |
| *The boy who is reading a book is John.* | SVC | *who* を主語とする関係節の中の進行形 |

どれも少年が本を読んでいます。*The boys reading a book are happy.* では、主節の *are* は複数の *boys* に一致します。
*The boy examining himself is John.* の再帰代名詞も、分詞句が説明する *boy* に合わせます。

| 名詞句 | 分詞の位置と形 | 名詞の役割 |
|---|---|---|
| *the sleeping boy* | 前置・現在分詞 | 少年が眠っている |
| *a broken chair* | 前置・過去分詞 | 椅子が壊されたとする読み |
| *the fallen tree* | 前置・自動詞の過去分詞 | 木自体が倒れた |
| *the book written by Mary* | 後置・過去分詞 | Mary が本を書いた |
| *the chairs being fixed by John* | 後置・現在分詞の受動形 | John が椅子を修理している |
| *the students having read this book* | 後置・完了形 | 学生たちがすでに本を読んだ |
| *the students having been examined by Mary* | 後置・完了受動形 | 学生たちがすでに Mary の診察を受けた |

**この断片での扱い**

- 前置は `pre-modified` で *sleeping / running / broken / written / fallen* の5語を扱います。
  目的語や *by* 句を伴う分詞句は後ろに置きます。*the written by Mary book* は解析できません。
- 後置の `ing-modifier` と `past-modifier` はどちらも `VP referential closed` を取ります。
  *a book to read* の *book* は *read* の目的語の空所に対応します。*a boy reading a book* の *boy* は *reading* の主語で、目的語はすでに *a book* です。
  `past-modifier` は受動の VP を要求し、*the boy slept* を「眠った少年」という名詞句にはしません。
- `meaning` は項の対応と完了を残します。*written* と *being written* の時間的な違いや、*broken* の結果状態の読みは意味表示で区別しません。
  *The book reading a boy is old.* も構文木は作れますが、本が読者になるため `Literal` は成立しません。
- *having ...* による後置修飾は硬い表現で、文脈や話者によって容認度が変わります。この断片では構造を検査するために許しています。
  普通の言い方には *the students who have read this book* もあります。

### 分詞構文と独立分詞構文

まずコンマで区切って、定形動詞を含む主節を探します。次に、分詞の前に主語があるかを見ます。

| 英文 | 分詞節の読み | 主節 |
|---|---|---|
| *Having read this book, Mary left.* | Mary がすでにこの本を読んだ | Mary が去った |
| *John having read this book, Mary left.* | John がすでにこの本を読んだ | Mary が去った |
| *Weather permitting, we will go.* | 天候が許せば | 私たちは行く |
| *Mary left, not having read this book.* | Mary はこの本をまだ読んでいなかった | Mary が去った |

最初の文でビューアの「意味上の主語」を見ると、破線で Mary と表示されます。
2文目の「分詞節の主語」は文中にある John です。この違いは再帰代名詞にも現れます。
*Examining herself, Mary left.* では Mary に合わせ、*Mary left, John examining himself.* では John に合わせます。

- **態と完了**　*Examined by John, Mary left.*、*Being examined by John, Mary left.*、*Having been examined by John, Mary left.* はいずれも John が診察する側、Mary が受ける側です。3文目の完了は意味表示にも残ります。最初の2文が示唆する時間関係の違いはまだ区別しません。
- **主語と空所**　`shared-part` は指示対象を持つ主節主語を共有します。天候の *it* は読者になれないため、*Having read this book, it rained.* は解析できません。独立分詞構文の `absolute-part` は分詞節自身の主語を取ります。*It raining, Mary left.* や *There being a problem, Mary left.* のように形式主語を明示することもできます。いずれも分詞節内で必要な目的語を満たします。
- **意味と解釈**　`circumstance` は分詞節の肯定・否定、分詞節の内容、主節の内容を保持します。*Weather permitting* を条件と読むのは文脈に基づく解釈で、時・理由・条件などの関係は自動判定しません。*Having read this book, this chair fell.* では構文木を作れますが、椅子が本を読むという解釈は `Literal` を満たしません。
- **入力の範囲**　平叙文の前か後ろに1節を置き、コンマと空白1個で区切ります。独立分詞構文の人称代名詞には主格を使う文語的な形を採りました。コンマの省略、*with* を伴う形、文中への挿入は今後の課題です。

### 主語を説明する二次述語

文末の語句をいったん外し、次にその語句が誰の状態や身分を表すかを考えます。

| 英文 | 動詞が作る文型 | 文末の語句が表す関係 |
|---|---|---|
| *She came home **a famous singer**.* | SV。*home* は方向を表す副詞 | 帰宅時に *She was a famous singer.* |
| *Tom left his office **tired**.* | SVO。*his office* が *left* の目的語 | 退室時に *Tom was tired.* |
| *Tom made Mary **tired**.* | SVOC。*make* が目的語と補語を取る | 結果として *Mary was tired.* |

最初の2文では、主語を説明する**描写的二次述語**（subject-oriented depictive）を VP に付ける分析を採りました。
1文目は帰宅時の身分を述べています。歌手になった時期や、帰宅によって有名になったという因果関係は表しません。
3文目の *tired* は目的格補語です。これは *make* が選ぶ別の構文です。

HPSG での付加詞の分析は Stefan Müller の [Depictive Secondary Predicates in German and English](https://hpsg.hu-berlin.de/~stefan/Pub/depiktiv-2006.html) を参考にしました。
この断片では `depictive : ∀ {g} → VP referential g → Secondary → VP referential g` として、局所的な主語の指示対象を動詞と二次述語で共有します。
`simultaneous` は出来事とその時の状態を組にします。[テスト](test/Positive.agda)の `depictive-pattern` と `depictive-roles` は文型の保存と項の対応を全ての対象 VP について検査します。

- *Which office did Tom leave tired?* でも *tired* が指すのは Tom です。目的語の空所は *which office* が埋めます。*his office* の所有者は文脈 `ρ` で指定でき、Tom と同一とは限りません。
- 解析では *come / go / leave / arrive* と *come / go / run home* の後に状態形容詞 *tired / happy / hungry* または不定の名詞句を置けます。個々の主語に身分を割り当てる読みを選び、複数なら *They came home famous singers.* とします。
  他動詞の *leave* の後では形容詞を扱います。目的語指向の付加詞や結果を表す二次述語一般は今後の課題です。
- 自動詞と他動詞の *leave* を登録したことで、*John seems to be too tired to leave.* には John が去る読みのほか、John を *leave* の目的語とする候補も残ります。後者の自然さはこの解析器では判断できません。
- *This book came home tired.* は構文上は成立します。本は疲れを感じる主体になれないという語彙上の仮定から `Literal` が成立しないことを別に検査します。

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

### 程度表現と冠詞の位置

**何が十分なのか**　*old enough* では年齢、*enough books* では本の数です。次の3文では *read* の主語と目的語にも注目してください。

| 例文 | 読む人 | 読むもの |
|---|---|---|
| *John is old enough to read this book.* | 主節と同じ John | *read* の直後の *this book* |
| *The book is easy enough for Mary to read.* | *for* の後の Mary | 主節の *the book* が *read* の目的語の空所を埋める |
| *John has enough books to read.* | この断片では本を持つ John | *to read* が修飾する *enough books* |

1文目を *John is too young to read this book.* に変えても、読む人と読むものは同じです。
[Syntax](src/English/Syntax.agda) の `degree-to` は *too* と *enough* で `ToModifier` を共有します。
`head-subject` は主語を共有し、`head-object` は動詞または前置詞の目的語に空所を要求します。
2文目の末尾に *it* を加えると、この読みでは目的語が重なります。3文目は名詞を修飾する `to-modified` です。[*a book to read*](#不定詞の各用法) と同じく、本を読み手とする構文木もあります。
形容詞の後と名詞の前の *enough* は British Council の[用法解説](https://learnenglish.britishcouncil.org/free-resources/grammar/b1-b2/using-enough)も参照してください。

**どの語が冠詞の次に来るか**　ビューアに次の句を文末記号なしで入力すると、左から順に各語の働きを確認できます。

| 入力 | 読み方 |
|---|---|
| *such an old book* | *such* の後で *old* の音に合わせて *an* を選ぶ |
| *so old a book* | *so old* が冠詞の前に出る。直後は *book* なので *a* |
| *too good an apple* | *too good* が冠詞の前に出る。直後は *apple* なので *an* |
| *as good a book as this one* | 最初の *as* が *good* の程度を示し、二つ目の *as* が比較対象を導く |
| *such good books* / *such good news* | 複数の可算名詞と不可算名詞には *a / an* を置かない |
| *all the books* / *both the books* / *half the book* | 定冠詞の前に置く。*both* は複数を要求し、*half the book* と *half the books* では動詞の一致も変わる |
| *no books* / *no such book* | *no* は名詞の数や量にかかる。*no such book* の *such* の後に *a* を置かない |
| *no less a scientist than John* | *no* は比較級 *less* を修飾する。*John is no taller than Mary.* でも *no* は比較級にかかる |

[Nominal](src/English/Nominal.agda) では *such* を数・可算性の指定を伴う限定詞とし、*so old a book* などは
`article-noun` で単数の可算名詞を要求します。*as … as* と *no less … than* は比較対象までを一つの名詞句に含める分析を採りました。
*such* の使い分けは Cambridge の[限定詞の解説](https://dictionary.cambridge.org/grammar/british-grammar/determiners-such)、
形容詞が冠詞より前に来る語順は [The Big Mess Construction](https://www.cambridge.org/core/journals/english-language-and-linguistics/article/abs/big-mess-construction-interactions-between-the-lexicon-and-constructions1/D45206A42B4A6255127FA55CE008CCAF) を参考にしました。

**扱う範囲**　通常の名詞句は `parse-np`、*what a good book*、*how difficult a problem*、*however difficult a problem* は
`parse-front-degree` で調べます。*what / how* は[感嘆文](#感嘆文と程度を尋ねる疑問文)の中でも解析できます。*however* の句は[譲歩節](#複合関係詞と譲歩節)での語順も確認できます。
`meaning` では過剰と十分を `excessive` と `sufficient` で区別します。数量を表す限定詞の作用域、実際の冊数や程度の基準は計算しません。
*The book is easy enough for this book to read.* のように *this book* が読む側に来る文は構文を作れますが、読み手の選択制限により `Literal` は成立しません。

### 感嘆文と程度を尋ねる疑問文

*It is a good book.* の補語を文頭に出して、感嘆の *what* を付けると *What a good book it is!* になります。
ビューアでは **前置した補語 C・名詞句** と、*is* の後ろの **← a good book** が対応します。
*What a good book it is.* と入力しても同じ構文と意味になり、再生成では入力した文末記号が残ります。

| 入力 | 文頭にある句の働き | 対応する語順 |
|---|---|---|
| *What a good book this is!* | *a good book* が主語を説明する名詞句 C | *This is a good book.* |
| *How good this book is!* | *good* が主語を説明する形容詞 C | *This book is good.* |
| *What a good book Mary reads!* | *a good book* が *reads* の目的語 O | *Mary reads a good book.* |
| *How carefully she reads!* | *carefully* が読み方を表す副詞 | *She reads carefully.* |

**主語と動詞の順序**　同じ *How difficult a problem* に続く部分を比べてください。

- *How difficult a problem **it is**!* は「なんて難しい問題なんだ」。主語の後に *is* が残ります。
- *How difficult a problem **is it**?* は「どれくらい難しい問題ですか」。直接疑問文なので *is* が主語の前に出ます。一般動詞なら *How carefully **does she read**?* のように *do* の活用形を使います。
- *I know how difficult **it is**.* の *how* 以下は *know* の目的語です。ここでは「どれほど難しいか」という間接疑問文として解析します。話し手が難しさに驚いているかどうかは判定しません。

**句だけの感嘆**　*What an old book!* では単数の可算名詞に冠詞を付けます。*What beautiful flowers!* は複数、*What good news!* は不可算なので冠詞を付けません。
*How beautiful!* も含め、述語がない場合は `short-exclamation` で句を保持し、主語や時制は補いません。文として入力するときは末尾に `!` が必要です。句の構造だけを見るには小文字で `what good news` と入力できます。

**モデルと範囲**　[Syntax](src/English/Syntax.agda) の `DegreeBody` は前置した句の種類と節内の役割を対応付けます。
目的語を前置すると動詞句に直接目的語の空所が必要です。副詞を前置するときは動詞句の目的語をすべて満たします。
[Semantics](src/English/Semantics.agda) では同じ節の内容に、程度の高さを表す `high-degree` と、程度を尋ねる `degree-inquiry` を区別して付けます。
`ClauseMeaning.force` は通常の定形節と感嘆を区別し、句だけの感嘆を `exclamative nothing` とします。

補語の前置は単純現在・過去の *be* までです。ここで `!` を使えるのは *What / How* の感嘆表現です。
[Cambridge の感嘆表現の解説](https://dictionary.cambridge.org/grammar/british-grammar/exclamations)にある口語の倒置や、平叙文に感嘆符を付ける形は未対応です。

### 副詞と形容詞の比較

| 構造 | 例 | 検査する制約 |
|---|---|---|
| `manner` | John reads this book carefully. | 様態の副詞を目的語の後に置く |
| `with-instrument` と `manner` | Which man did Mary examine carefully with a telescope? | 修飾語を重ねても *examine* の目的語の空所が残る |
| `compare-to greater` | John is older than Mary. / They were more careful than her. | 形容詞に応じて比較級を選び、*than* の後に目的格の名詞句を置く |
| `compare-to no-greater` | John is no taller than Mary. | *no* を比較級の前に置く |
| `compare-to equal-degree` | John is as old as Mary. | *as* の間には原級を置く |

`*John is older as Mary.` は解析候補がありません。*Mary is happier than this book.* は解析できますが、
比較対象の両方に *happy* の選択制限を課すため `Literal` は成立しません。

**原級・比較級・最上級**　*John is not as old as Mary.* の *not* は節の否定です。*as* と *as* の間には原級の *old* が残ります。
[形容詞の比較](https://dictionary.cambridge.org/uk/grammar/british-grammar/comparison-adjectives-bigger-biggest-more-interesting)と[副詞の比較](https://dictionary.cambridge.org/grammar/british-grammar/comparison)で、比較級と最上級の作り方を比べられます。

| 見るところ | 例 | 構文木で確認すること |
|---|---|---|
| 語形 | *Mary is better than John.* / *Mary is the best.* | *good* の比較級と最上級。*bad* は *worse / worst* |
| 比較の向き | *John is less careful than Mary.* | *less* の後ろは原級、比較の基準は *than* |
| 差と倍率 | *much older than Mary* / *two years older than Mary* / *twice as old as Mary* | 比較級を強める *much*、差を表す *two years*、同等比較につく *twice* |
| 副詞 | *John runs faster than Mary.* / *John runs fastest.* | *fast* の比較級と最上級が *runs* を修飾する |
| 比較範囲 | *John is the oldest boy in this class.* / *John is the oldest of the three.* | *in this class* は所属集団、*of the three* は候補の集合 |
| 数の一致 | *The best books are old.* / *One of the oldest books is red.* | 後者は *books* が複数、句全体は *one* に合わせて単数 |

[Rank](src/English/Nominal.agda) の二つの添字は名詞の数と句全体の数です。*one of* には `Rank plural singular` だけが使えます。
`*One of the oldest book is red.` は集合の名詞、`*One of the oldest books are red.` は主語と動詞の一致で失敗します。
*John is the oldest boy in this class.* の *in this class* はここでは最上級の比較範囲に結び付けています。

**数量と比較節**　ビューアで *John reads more books than Mary does.* を開くと、*does* に続く「比較節で省略した部分」に *read* と *books* が現れます。
比較するのは各自が読む本の冊数です。両者が同じ本を読んだと主張する文ではありません。
[比較節の省略](https://dictionary.cambridge.org/us/grammar/british-grammar/comparison-clauses-bigger-than-we-had-imagined)を扱うため、動詞と名詞の情報を一度だけ保持し、二つの主語に適用します。

| 比較するもの | 名詞句が続く例 | 節が続く例 |
|---|---|---|
| 性質 | *John is older than her.* | *John is older than she is.* |
| 様態 | *John runs faster than her.* | *John runs faster than she does.* |
| 個数 | *John reads fewer books than her.* | *John reads as many books as they do.* |
| 量 | *John has as much water as Mary.* | *John has less water than Mary did.* |

この断片では、代名詞だけなら目的格、比較節の主語なら主格を使い、残る *do* または *be* は比較節の主語と時制に合わせます。
*John reads more books than this book does.* は構文を作れますが、省略された *read* の読み手が本になるため `Literal` は成立しません。
*more* は複数名詞と不可算名詞の両方に使えます。[less と fewer](https://dictionary.cambridge.org/grammar/british-grammar/less-and-fewer) は学校文法の区別を採り、口語で聞かれる *less books* は対象外にしています。

**反復と相関比較**　*This book is more and more difficult.* では一つの性質が次第に変化します。
*The more I read, the more I learn.* では二つの節の変化が対応します。最初の *more* は他動詞の *read* の目的語（読むものの量）、または自動詞の *read* の程度（どれだけ読書するか）に対応します。二つ目の *more* は *learn* の程度を表します。
ビューアの「相関比較」では、第1節の *read* について、上の2通りと現在形 /riːd/・過去形 /red/ を組み合わせた4件を切り替えられます。一般的な傾向を述べるなら現在形が自然です。解析では文脈から意図した時制を絞り込みません。

**範囲**　副詞の比較は動詞句の末尾、比較節は名詞句と定形の *do / be* が残る形、相関比較は単純現在・過去の二つの節で扱います。
[差を表す数量句](#副詞的目的格と数量句)は *one year younger / two years older / two meters taller* など、倍率は *twice*、最上級の明示的な範囲は *in this class / of the three* を実装しました。
任意の数詞、比較節で動詞句をすべて発音する形、実際の年齢・個数などの大小関係の計算は未対応です。

## 名詞句の等位接続

*Mary saw John and Tom read this book.* をビューアに入力し、二つの候補を切り替えてみてください。
どこまでが *saw* の目的語かを見ると、*read* の読み方も分かります。

| *and* が結ぶもの | 文の区切り | 意味 |
|---|---|---|
| 名詞句 | Mary saw **[John and Tom]** read this book. | メアリーはジョンとトムがこの本を読むのを見た。*read* は知覚動詞に続く原形 /riːd/ |
| 節 | **[Mary saw John]** and **[Tom read this book]**. | メアリーはジョンを見た。トムはこの本を読んだ。*read* は第2節の過去形 /red/ |

一つ目の木では、`and-np john tom` が動詞の目的語で、二人とも読む側です。二つ目の木では、[節の接続](#節の接続と省略)を表す `linked` が二つの節を結びます。
解析時には *John* だけで目的語を終える候補も残すため、後続の語がどちらの構造にも合えば両方の木を返します。

### 格と主語の一致

| 役割 | 例文 | 検査すること |
|---|---|---|
| 主語 | *John and I are here.* | 左右とも主格で、全体は一人称複数 |
| 目的語 | *Mary saw John and me.* | 代名詞を目的格にして、二人を一つの目的語にまとめる |
| 前置詞の目的語 | *Mary talked to John and me.* | *to* が名詞句全体を目的語に取る |
| 疑問文の主語 | *Do John and Mary sleep?* | 前に出た *do* が複数の主語に一致する |
| 不定詞の意味上の主語 | *Mary persuaded John and Tom to examine themselves.* | 目的語の二人が *examine* の主語になり、再帰代名詞の形を決める |

この断片は [*and* で二つの名詞句を結んだ主語に複数の動詞形を使う規則](https://owl.purdue.edu/owl/general_writing/grammar/subject_verb_agreement.html)を採用しています。
人称は左右の順にかかわらず、話し手を含めば一人称、話し手を含まず聞き手を含めば二人称、それ以外は三人称とします。
*John and I examine ourselves.*、*You and John examine yourselves.*、*John and Mary examine themselves.* を比べてください。
*you* の単数・複数にはそれぞれ木がありますが、*you and John* 全体はいずれも二人称複数です。

代名詞の格は書き言葉を想定しています。[会話では主語に目的格が現れることもあります](https://dictionary.cambridge.org/grammar/british-grammar/pronouns-personal-i-me-you-he-him-etc)が、ここでは *Me and John are here.* を主格の条件で退けます。
*Mary saw John and I.* では目的格の *me* を案内します。*Mary saw John and I slept.* まで続けば、*I* は独立した節の主語として解析できます。

[正例と反例](test/Positive.agda) の `joined-object-roles` は *Mary saw John and Tom.* の意味を `two seeV maryE (groupE johnE tomE)` とします。
`Literal` は各成員について動詞の制限を検査します。*John and this book sleep.* にも木がありますが、本が眠るという字義どおりの読みは成立しません。
この構文で結べるのは `NP referential` 同士です。[天候の形式主語](test/negative/ConjunctWeather.agda)、[存在文の *there*](test/negative/ConjunctThere.agda)、[出来事を表す主語](test/negative/ConjunctEvent.agda)を結ぶ項は型検査で失敗します。
名詞句の *or / nor*、コンマを使う列挙、二つを一組の単数とみなす読み、集団全体と各成員に分けた読みの区別は今後の課題です。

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

前置した従属節の後にはコンマと空白1個を置きます。従属接続詞は *if*, *because*, *when* と[目的の *so that*, *in order that*](#目的の不定詞と副詞節)、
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

節の接続の対象は、平叙文の最上位での2節です。[名詞句の等位接続](#名詞句の等位接続)と組み合わせると、*John and Mary read this book and sleep.* のように二人が両方の動詞の主語になる文を作れます。主語共有は同じ単純現在・過去の肯定形、
VP 省略は時制・法助動詞・相を共有する肯定の *and … too* に限ります。

### 仮定法と条件文

ビューアで *If I were you, I'd leave.* を開くと、条件節は *I were you*（SVC）、帰結節は *I would leave*（SV）です。
*leave* は原形なので *I'd* の展開は *I would* に決まります。構文木が2件あるのは、*you* が「あなた」と「あなたたち」のどちらも指せるためです。
*I'd leave if I were you.* と順序を変えても、どちらが条件でどちらが帰結かは同じです。

次に *If Mary left, John would leave.* を試してください。構文木は1件ですが、次の二つの読みがあります。

- **仮定法過去**　「もしメアリーが帰るなら、ジョンも帰るだろう」。過去形の *left* で、今やこれからのことを仮定しています。
- **過去の習慣**　「メアリーが帰ると、ジョンもよく帰った」。この読みでは両方の出来事が過去のことです。

[English.Conditionals](src/English/Conditionals.agda) の `conditional-readings a` は解析候補 `a` から読みの候補を返します。
`imagined` の引数は語順にかかわらず、条件の時、帰結の時の順です。次の表はこの断片で付ける代表的な読みです。

| 英文 | 条件と帰結 | 読み |
|---|---|---|
| *If Mary leaves, John leaves.* | 現在の条件と帰結 | `open-present` |
| *If it rains, Mary will leave.* | 未来の条件と帰結 | `open-future` |
| *If Mary left, John left.* | 過去の条件と帰結 | `open-past` |
| *If Mary left, John would leave.* | 今やこれからの仮定、または過去の習慣 | `imagined nonpast nonpast` / `past-habit` |
| *If Mary had left, John would have left.* | 仮定法過去完了。過去の条件と過去の帰結 | `imagined earlier earlier` |
| *If Mary had left, John would be happy.* | 混合仮定法。過去の条件と現在の帰結 | `imagined earlier nonpast` |
| *If Mary were careful, she would have read the book.* | 混合仮定法。普段の性質と過去の帰結 | `imagined nonpast earlier` |

**仮定法の *were* を使える位置**　通常なら *was* になる主語にも、条件節の定形の *be* に限って `were-if` を使えます。
補語を伴う *were tired*、進行形の *were examining herself*、受動態の *were examined* が該当します。
*If Mary were examining herself, she could leave.* で、再帰代名詞の一致は引き続き Mary が決めます。
*they were* などは通常の過去形と同形なので、解析時は一つの木にまとめます。
*I were tired.* や、間接疑問の *I wonder if Mary were tired.* にはこの規則を使いません。

**この断片の仮定**　特別な *were* の帰結節には *would / could / might / should* を要求します。
*If I were a teacher, I will leave.* では *will* の位置にこの制限を表示します。
通常の活用で組み立てられる条件文には、意志を表す *will* など、文脈が必要なものもあります。
未分類の組み合わせには `other-condition` を返します。過去形や完了形から推定した読みだけでは、実際に何が起きたかは確定しません。
*wish* の補文や、*Were I …* のように *if* を省く倒置は未対応です。用法の参考に Cambridge の[条件文の解説](https://dictionary.cambridge.org/grammar/british-grammar/second-conditional)があります。

## 倒置・強調・分裂文

*Never have I seen such a thing.* は「そんなものは一度も見たことがない」という平叙文です。
ビューアの「通常語順」と「否定語の前置」で、*have* と *I* の位置を比べられます。

| 通常の語順 | 否定の副詞句を文頭に置いた語順 | 主語の前に出る語 |
|---|---|---|
| *I have never seen such a thing.* | *Never have I seen such a thing.* | 完了の *have* |
| *John is never tired.* | *Never is John tired.* | 連結動詞の *is* |
| *Mary can rarely leave.* | *Rarely can Mary leave.* | 法助動詞の *can* |
| *John never saw Mary.* | *Never did John see Mary.* | 過去を示す *did*。後ろは原形の *see* |

[否定表現による倒置](https://learnenglish.britishcouncil.org/free-resources/grammar/c1/inversion-after-negative-adverbials)のうち、ここでは *never / rarely / seldom / hardly ever* を扱います。
`frequency-form` が語順を選び、`frequency-order` は両方の `interpret` が等しいことを示します。
*Rarely can Mary leave.* に疑問文の依頼の読みは加わりません。
*Never I have seen such a thing.* では *Never* の直後で倒置が必要だと表示します。

**強調の *do***　*John reads this book.* に対し、*John does read this book.* は「ジョンは確かにこの本を読む」と肯定を強調できます。
[強調の助動詞](https://dictionary.cambridge.org/grammar/british-grammar/do)の *do / does / did* が主語と時制に合い、後続の一般動詞は原形です。
*Mary does leaves.* はこの制約に触れます。強調の有無は `ClauseForm` に残し、命題と量化の作用域は通常の肯定文と同じにしています。

**分裂文**　[It で始まる分裂文](https://dictionary.cambridge.org/grammar/british-grammar/cleft-sentences)では、*It was* などの直後に伝えたい情報の中心（焦点）が来ます。
ビューアでは外側を SVC と表示し、焦点の名詞句と後ろの節の対応を矢印で示します。

| 分裂文 | 焦点を戻した文 | 焦点の役割 |
|---|---|---|
| *It was Mary who saw John.* | *Mary saw John.* | 見た人。後続節の主語 |
| *It was Mary that John saw.* | *John saw Mary.* | 見られた人。動詞の目的語 |
| *It was Mary that John talked to.* | *John talked to Mary.* | 話しかけた相手。前置詞の目的語 |

後続節の主語に対応する場合、この断片では *that* か、人を表す場合の *who* を残します。
目的語なら *It was John whom Mary saw.* のように人に *whom* も使え、*It was John Mary saw.* のように標識を省略できます。
*It was John who Mary saw him.* では *him* が目的語の位置を埋めるため、焦点を対応付けられません。
[Syntax](src/English/Syntax.agda) の `Dependency` で主語の要求と非主語の空所を分け、[意味表示](src/English/Semantics.agda)の `focused` に焦点と後続節の時制・項の対応を残します。

*It was the book that Mary read.* には二つの構文木があります。「指示の it」では「それはメアリーが読んだ本だった」と読み、関係節が *book* を修飾します。
「分裂文の it」では「メアリーが読んだのはその本だった」と読み、*the book* が焦点になります。

**この断片の仮定**　外側の *be* は常に単数の *it* に合わせます。*It is the boys who are tired.* の後続節では複数の *boys* に合わせます。
主語に対応する代名詞は、日常的な *It is me who is happy.* と、改まった *It is I who am happy.* を区別して検査します。
この段階では独立した平叙文を対象にします。*not only* による倒置、時や場所の副詞句を焦点にする分裂文、疑似分裂文、焦点の排他性や頻度の作用域は未対応です。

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
*cannot* と *need not* は法助動詞の外に否定、*must not* と *will not* は内側に否定を置きます。
*may not* では[二通りの順序](#法助動詞の読みを比べる)を残します。同じ時制・否定の位置に対応する複数の用法は一つの式にまとめます。
量化子が二つならその前・間・後にこのまとまりを置きます。隣接する全称同士や存在同士は順序を一つにまとめます。
時制・様相・相の具体的な解釈は `Model` で指定します。テストでは *can* を二つの状況のうち少なくとも一方で
成り立つこととし、各状況で一人ずつしか去れない場合に上の二つの読みの真偽が分かれることを確認します。

`scope` の対象は、指示的な主語を取る単文の平叙文のうち、SV、形容詞または *a/an* ＋普通名詞の SVC、名詞句目的語の SVO、再帰形、
動作主を示す *by* 付き受動文です。名詞句は *every* と *a/an* による量化、固有名などの固定表現、
代名詞、無修飾の単数の *this/that/the* を扱います。この三つの限定詞には主要部の代表個体を使います。
*This is a book.* の *a book* は `has-noun` で主語の性質を表します。新たに本を表す変数を導入することはありません。
*have to / need to / be able to* と一般動詞の *dare* は、単純形で一段だけ使う場合に下位の述語の作用域を計算します。
*Mary need not leave.* と *Mary does not have to leave.* は同じ式になります。*She will have to leave.* など様相を重ねた文、関係節や他の補文を含む文などには `outside-fragment` を返します。これは作用域の計算範囲を示します。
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

Kim & Sells, *English Syntax: An Introduction*（2008）の第7章を参考に、
HPSG の主語要求の共有や結合価を、依存型のインデックスと再帰的な意味解釈で表しました。

`meaning` が構文木を記号的な命題に変換し、`Literal` がその語彙の選択制限を満たすかを表します。
`refl` は両辺を計算すると同じ項になることを示します。例えば歯科医が Pat を診察する文では、
能動・受動を入れ替えても *likely* の下で得られる命題は同じです。
*eager* の場合は希望する人物が変わり、両辺の等しさから矛盾を導けます。
[Positive.agda](test/Positive.agda) にはこの両方と、意味的に不自然な読みを排除する証明があります。

| ファイル | 担当 |
|---|---|
| [Features](src/English/Features.agda) | 主語の種類、空所、人称・数・格、時制・極性・法助動詞・相、可算性、個体、意味素性 |
| [Nominal](src/English/Nominal.agda) | 名詞句の構造、限定詞と名詞の組み合わせ、形容詞・前置詞句・関係節・不定詞・分詞による修飾 |
| [Inventory](src/English/Inventory.agda) | 引数のないコンストラクタを型検査時に一覧化するマクロ |
| [Adjectives](src/English/Adjectives.agda) | 一般形容詞の語形・用法・意味役割と選択制限 |
| [Verbs](src/English/Verbs.agda) | 見出し語ごとの活用、語義、結合価、目的の不定詞や二次述語の可否 |
| [Lexicon](src/English/Lexicon.agda) | 語彙クラス、形容詞・動詞の用途別の集約、項ごとの役割と選択制限 |
| [Syntax](src/English/Syntax.agda) | VP の結合、空所の伝播、wh 疑問文・関係節に共通する依存、文の形成 |
| [Semantics](src/English/Semantics.agda) | 代名詞の解釈、引数の対応、態の正規化、選択制限の検査 |
| [Scope](src/English/Scope.agda) | 束縛変数、量化と作用域の候補、有限モデルでの真偽の評価 |
| [Clause](src/English/Clause.agda) | 定形節、文の種類、節の前置と省略の条件、定形・非定形で共有する助動詞の順序と語形の要求 |
| [Morphology](src/English/Morphology.agda) | 名詞の単複、冠詞、代名詞の格変化、定形・原形・分詞 |
| [Conditionals](src/English/Conditionals.agda) | 条件と帰結の時、仮定と過去の習慣の読み分け |
| [Modals](src/English/Modals.agda) | 法助動詞・準助動詞の用法、時の解釈、否定の作用域の候補 |
| [Linearize](src/English/Linearize.agda) | 助動詞の配置、語順、文頭の大文字化と句読点 |
| [Contractions](src/English/Contractions.agda) | 語の分割、助動詞の位置に応じた短縮形、元の綴りの復元 |
| [Parse](src/English/Parse.agda) | 語形と語順に合う構文木の列挙、未知語と解析が止まった位置の報告 |
| [Patterns](src/English/Patterns.agda) | 節ごとの基本五文型、目的語と補語の種類の表示 |
| [DSL](src/English/DSL.agda) | 前置・中置・後置と mixfix 記法による例文の組み立て |

## 実装の範囲

- HPSG の素性構造の一部を型で近似しています。1つの VP が保持する非主語の空所は最大1個です。
- 疑問詞には *who*、*what*、*which* ＋可算名詞、[*whose* ＋可算名詞・*whom*・前置詞を伴う疑問句](#所有格と前置詞を伴う疑問句)、程度の *how*、[個数と量の疑問句](#個数と量の疑問句)、[疑問副詞と期間・距離の疑問句](#疑問副詞と数量の疑問文)を使えます。定形補文を越えて主語や前置詞句全体を取り出す形は未対応です。
- 関係節は制限用法・非制限用法と *-ever* の自由関係節を扱います。*whose* は主語や目的語になる名詞句に使えます。補語の空所は同じ節の be に続く位置、前置詞句の前置は登録した動詞と前置詞の組み合わせに限ります。出来事を受ける *which* は平叙文の末尾で主語になる形を扱います。
- `meaning` は暗黙の一般人と省略された動作主を暫定的に `personE` で代表させています。`scope` は節をまたぐ量化や程度の閾値を扱いません。
- 有生性などは小さな固定の語彙表で与えています。擬人化、比喩、語義や文脈による違いは今後の課題です。
- 証明の対象はこの断片に明記した仮定から導かれる性質です。自然言語としての容認度は例文と照らし合わせて改善していきます。
