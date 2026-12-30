# english-agda の開発計画

## 目標

中学・高校で出会う語彙を中心に、現代標準英語の主要な文法現象を Agda でモデル化する。
ある英文にどんな構造と読みがあり、語順や語形を一つ変えるとどの規則に触れるのかを、例と証明で説明できるようにする。
当面の対象は一文とその中の埋め込み節。方言差、談話全体の照応、比喩や世界知識に基づく容認判断は範囲外とする。

第一期（1〜9）で単文の生成・解析から量化と束縛までの代表例を実装した。
[第二期](#第二期の開発順序)（10〜19）では、節の種類、準動詞の使い分け、語順の変化を中心に統語判断の範囲を広げる。
[対応表](coverage.md)で構文木・生成・解析・不適格な例の排除・意味解釈を個別に確認できるようにする。
Raising、Control、Tough、Degree の対比は既存の区別が失われていないかを検査する回帰例として残す。

試作もこのリポジトリの作業ツリーで進める。規則の変更と語彙の一括追加を分け、差分から各変更の理由を追える大きさに保つ。

### 残すものと作り替えるもの

| 現在の設計 | 扱いと理由 |
|---|---|
| [Syntax](src/English/Syntax.agda) の `VP k g` | 主語要求 `k` と非主語の空所 `g` を独立に保つ。`closed` の VP にも主語は必要。疑問文や関係節でもこの区別を使う。 |
| [Lexicon](src/English/Lexicon.agda) の語彙クラスと意味役割 | 既存のクラスとフレームを優先する。語義ごとに取れる補語を記述し、同じ型の語を差し替えても規則が働くようにする。 |
| [Semantics](src/English/Semantics.agda) の `meaning` と `Literal` | 構文木の成立、意味表示、文字どおりの読みの成立を別々に検査する。意味的に奇妙な文も構築可能に保つ。 |
| [Nominal](src/English/Nominal.agda) の `NounPhrase` と [Features](src/English/Features.agda) の `Entity` | 名詞句の構造と指示対象を分離した。[Syntax](src/English/Syntax.agda) で `NP = NounPhrase Dependency` とし、普通名詞句の主要部と関係節の条件を保持する。 |
| [DSL](src/English/DSL.agda) の `_does_` や `_seems-to_` | 構文木を作る略記に保つ。`_does_` は現在 `simple` の別名なので、英文に助動詞 *does* を出すかどうかは別に決める。 |
| `be-tough` と `be-degree` | 空所を解消して VP を作る。従来の `tough` と `degree` は `simple` と組み合わせる略記として残した。 |

Agda の `data VP` は別モジュールからコンストラクタを追加できない。
当面は再帰する構文木を `English.Syntax` に集め、独立に変更できる語形変化・語順・解釈・解析を外に分ける。
単語を一つ足すたびに `VP` とその解釈に分岐が増える場合は、まず語彙フレームに移せる情報を探す。
基本文を作るために Tough 固有の引数を渡す必要が生じたら、その境界を作り直す。
その際は、既存の対比例と証明した性質を移行の基準にする。新旧の表現を比較できたら、重複した実装を整理する。

## 第一期の実装記録

### 1. 既存の対比を両方の Agda で検査する（完了）

- [CI](.github/workflows/ci.yml) に Debian trixie の Agda 2.6.4.3 と、手元の mise と同じ 2.9.0 の検査を設定した。
- [scripts/test.sh](scripts/test.sh) は旧版の `existential != referential` と新版の複数行の診断を受け付け、不一致の両辺と型を照合する。
- 両版で正文と証明が通り、失敗例 9 件が意図した理由で拒否されることを確認した。構文エラーや import 失敗に置き換えるとテストは失敗する。

### 2. 一つの構文木から英文と意味の両方を得る（完了）

[Positive.agda](test/Positive.agda) で `reading-example` を `john does (read-book this-book)` と定義し、この例を起点に次を検査した。

| 観点 | 確認した結果 |
|---|---|
| 統語 | `transitive readV this-book` は `VP referential closed` になり、`john` と結合できる。 |
| 意味 | 任意の文脈 `ρ` で `meaning ρ reading-example` は `two readV johnE bookE` に簡約され、`Literal ρ reading-example` も成立する。 |
| 語形と語順 | `linearize reading-example present-affirmative` は `"John reads this book."` に簡約される。 |
| 一般性 | `Mary examines Pat.` と `John sleeps.` も同じ主語・述語の結合規則で生成できる。 |

[Morphology](src/English/Morphology.agda) で語形を選び、[Linearize](src/English/Linearize.agda) で語を並べる。
第2段階では `SimpleVP` で対象を `unary` と `transitive` に限った。*This book sleeps.* は生成できても `Literal` が成立しない。
この時点では *John seems to leave.* を構築できても、生成に必要な `Clause` は作れなかった。第6段階で対応した。

### 3. 一致と格を導入し、短い英文を往復させる（完了）

[Parse](src/English/Parse.agda) は生成と同じ語形表を使い、主語、述語、必要な目的語の順に候補を列挙する。
各候補は `Sentence` と、その木を生成する形式（第5段階から `ClauseForm`）を持つ。代名詞の指示対象は解釈時に `ρ : Pronoun → Entity` で与える。

- *She examines him.*、*I examine him.*、*They examine him.* で、生成結果と解析後の木の両方を検査した。
- *You examine him.* は単数・複数の両方の木を返す。*This book sleeps.* は `Literal` が成立しなくても往復できる。
- `*They examines him.`、`*Her examines him.`、`*She examines he.` はそれぞれ一致、主格、目的格を崩すと候補がなくなる最小対。`*` は入力に含めない。
- *She glorps him.* は `unknown-word "glorps"` を返す。綴りと句読点の扱い、探索範囲は [README](README.md#英文から構文木を探す) に記載した。

第3段階の完了時に、名詞句25種と述語の全組み合わせ（`25 × 5 + 25 × 6 × 25 = 3,875` 通り）について、
生成後の解析候補が *you* の単複を含めて期待通りになることを両版で確認した。
通常の `make test` では [Positive.agda](test/Positive.agda) の代表例を検査する。

### 4. 名詞句と基本五文型を組み立てる（完了）

- [Nominal](src/English/Nominal.agda) で同じ `bookN` から *this book* と *these books* を作り、限定詞の型で可算性と数を制約した。名詞の前には形容詞を一つ置ける。
- SV・SVO に、形容詞を補語とする SVC・SVOC と二重目的語の SVOO を加えた。五文型の代表例で生成と解析の往復を検査した。
- *John showed Mary the problem.* と *John showed the problem to Mary.* の意味役割の一致を、交替可能な動詞と任意の項について証明した。
- *John explained the problem to Mary.* は往復できる。`*John explained Mary the problem.` は解析候補がなく、[二重目的語の構築](test/negative/ExplainDoubleObject.agda)も型検査で失敗する。
- 例文に必要な単純過去を肯定平叙文の語形として追加した。*I read these books.* は現在・過去の各候補を残す。

完了時に、普通名詞句375通りを主語とする現在形の SVC で綴り・一致・解析結果を両版で確認した。
第4段階では、既存の9件に可算性・二重目的語を加えた11件のコンパイル失敗例を検査した。

### 5. 定形節・助動詞・態を組み合わせる（完了）

- [Clause](src/English/Clause.agda) で主語・述語の組に時制、極性、法助動詞、相を与えた。*John reads this book.* と同じ木から *Does John read this book?* と *John does not read this book.* を生成し、解析で復元した。
- [Linearize](src/English/Linearize.agda) と [Parse](src/English/Parse.agda) は定形の位置と助動詞の語形選択を共有する。`*Does John reads this book?` は候補0件。定形を *do* の後に置く例と現在分詞を完了の *have* の後に置く例を加え、コンパイル失敗例は13件になった。
- 動作主を明示した受動文と能動文で、同じ節の指定なら意味表示が一致することを証明した。`interpret` は文の種類と時制・極性・法助動詞・相を記録し、真理条件や作用域の計算は保留した。

完了時には一般動詞・コピュラ・受動の代表文に対し、文の種類2通り、時制2通り、極性2通り、法助動詞の有無と種類4通り、相4通りを組み合わせた384件で、綴りと解析の往復を両版で検査した。通常の `make test` では代表例を検査する。

### 6. 補文と既存構文を合成する（完了）

- [Lexicon](src/English/Lexicon.agda) の `ComplementPredicate` に that 節、不定詞、動名詞の区別を持たせた。*try to read* と *try reading* はそれぞれの語義で往復できる。*enjoy* に不定詞や that 節を与える項は型検査で失敗する。
- [DSL](src/English/DSL.agda) の `embed-that` で既存の `Clause` を補文にできる。*Does she think that he did not read this book?* は主節だけが倒置され、下位の主語・過去・否定が解析と意味表示に残る。
- すべての VP に語形と語順を定義し、生成範囲を限定していた `SimpleVP` を取り除いた。*Mary expects it to rain.* は往復でき、天候の *it* に独立した意味役割を与える *persuade* の分析は構築できない。
- [Parse](src/English/Parse.agda) では、VP を解析するたびに空所の種類を上位の述語へ渡す。第6段階では主節、that 節、動名詞に `closed` を要求した。埋め込みの深さの上限は入力の語数から求める。

#### Tough と Degree の埋め込み

```agda
combined : Sentence
combined = this-book seems-to (be-tough easyA direct read-gap)
```

1. [fill-meaning](src/English/Semantics.agda) で、解釈中に空所の名詞句を渡す方法と先に `fill-gap` で埋める方法の一致を証明した。Raising や Control を挟む場合も含む。
2. [Positive.agda](test/Positive.agda) の `tough-preserved` と `degree-preserved` で、任意の適格な項について旧来の読みが保たれることを示した。
3. *This book seems to be easy to read.* で *read* の目的語が本になることを確認した。[目的語を二重に与える項](test/negative/RaisedToughSaturated.agda)は型検査で失敗する。*Do these books seem to be easy to read?* は往復でき、*Do* を *Does* に替えると解析候補は0件になる。
4. *This problem seems to be too difficult to be mentioned.* は Degree の主語読みで往復できる。*too* を除くと Tough の要求する空所がない。前置詞の目的語が空いている *The hospital is difficult to be admitted to.* は往復できる。

完了時に、主節を疑問文にして that 節の述語3種に時制・極性・法助動詞・相を組み合わせた192件と、
Raising・Control の不定詞48件、動名詞6件の計246件で綴りと解析結果を両版で検査した。
第6段階でコンパイル失敗例は16件になった。対象とした準動詞の範囲は [README](README.md#補文を選ぶ語彙) に記した。

### 7. wh 疑問文と関係節で依存を共有する（完了）

- [Syntax](src/English/Syntax.agda) の `Dependency` で主語だけが足りない場合と、明示した主語に加えて非主語の空所がある場合を区別した。*Which book did Mary read?* と *the book that Mary read* は同じ `object-site direct mary read-gap` を使う。
- [Linearize](src/English/Linearize.agda) と [Parse](src/English/Parse.agda) で、目的語を問う主節だけを倒置した。*Who reads this book?* の主語との一致、*Which chair did Mary sit on?* の前置詞の残留を検査した。名詞句単独の `parse-np` と文全体の `parse` は同じ規則を使う。
- that 節・不定詞・動名詞の内部から非主語の空所を渡せるようにした。*Which book did John say that Mary read?* で読むのは Mary になる。関係節は依存を内部で完結させる。島の扱いと対象範囲を [README](README.md#長距離依存と関係節の島) に記した。
- [Positive.agda](test/Positive.agda) の `object-site-meaning` で、任意の非主語の依存について、空所を先に埋めた文と解釈が一致することを証明した。関係節内の選択制限に違反しても構文木を復元できることも検査した。

完了時に wh 疑問文・関係節のそれぞれで主語と直接目的語を対象に、時制2通り、極性2通り、法助動詞4通り、相4通りを組み合わせた計256件の綴りと解析結果を両版で検査した。
第7段階でコンパイル失敗例は19件になった。

### 8. 修飾・接続・比較を組み合わせる（完了）

- **前置詞句**　*I saw a man with a telescope.* の解析候補は2件。VP 修飾の道具読みと NP 修飾の所持読みで、任意の文脈でも意味表示が異なることを [Positive.agda](test/Positive.agda) の `distinct-attachments` で証明した。*Mary examined the man with the computer.* でも同じ2通りを復元した。
- **副詞**　VP 末の様態副詞と道具の前置詞句は空所をそのまま渡す。*Which man did Mary examine carefully with a telescope?* で目的語の復元と意味役割を検査した。
- **比較**　*older than*、*more careful than*、*as old as* などを形容詞から生成し、解析で比較の種類を復元した。`Literal` では比較対象の両方に形容詞の選択制限を課す。
- **従属節・条件文**　*because*, *when*, *if* で2節を結んだ。*If it rains, Mary will leave.* と *Mary will leave if it rains.* を同じ木から生成した。任意の従属節について前置による意味表示の保存を証明した。
- **等位接続・省略**　*and*, *or*, *but* による節の接続と、単純時制の肯定文での主語共有を扱った。*John reads this book and they do too.* では主語の一致と VP の復元を検査した。省略を許す任意の木について、省略前後の意味表示の一致を証明した。

完了時に、VP 省略で一般動詞・コピュラ・受動の3種類に時制2通り、法助動詞4通り、相4通りを組み合わせた96件で綴りと解析結果を両版で検査した。
第8段階でコンパイル失敗例は23件になった。対象範囲は [修飾と比較](README.md#修飾と比較) と [節の接続と省略](README.md#節の接続と省略) に記した。

### 9. 量化・束縛・作用域を区別する（完了）

- **量化**　*Every student read a book.* の解析候補は過去形の1件。[Scope](src/English/Scope.agda) で同じ木から ∀∃ と ∃∀ の読みを得た。学生2人が別々の本を一冊ずつ読む場合と同じ一冊を読む場合で、各読みの真偽を [Positive.Classroom](test/Positive.agda) で検査した。
- **束縛**　`Formula n` の添字で、参照できる変数の数を制限した。*Every student examines themselves.* では同じ変数が二つの項を埋める。*John persuades Mary to examine herself.* で下位の主語と再帰形が一致し、*himself* に替えると解析候補がなくなる。
- **作用域**　*Every student did not leave.* と *Every student can leave.* で、量化子を否定や法助動詞の内側と外側に置くと真偽が変わるモデルを示した。時制を最も外側に置くなど、ここで採用した仮定は [README](README.md#量化と作用域) に記した。
- **検査の区別**　*Every book sleeps.* は生成・解析でき、`Literal` は成立しない。*every* と複数形の組み合わせ、天候の *it* に対する再帰形、束縛先のない変数の3件を加え、コンパイル失敗例は26件になった。

完了時に *Every student read a book.* の時制2通り、極性2通り、法助動詞4通り、相4通りを組み合わせた64件で、生成・解析の往復と作用域の候補数を両版で確認した。
さらに人称代名詞8形を主語にして再帰形の選択と解析を確認した。通常の `make test` では代表例を検査する。

## 第二期の開発順序

各段階で、同じ語や句を別の位置に置いたときに判断が変わる例を先に決める。
例文の語彙は必要に応じて追加する。表の英文には今後の目標も含む。現在の検査範囲は [coverage.md](coverage.md) に記録する。

| 段階 | 文法項目 | 代表例 | 何を判定するか |
|---|---|---|---|
| 10（完了） | [間接疑問文](README.md#間接疑問文) | *I wonder whether he will come.* | 疑問節を選べる述語、主節だけの倒置、埋め込み節内で完結する wh 依存 |
| 10.5（完了） | [五文型の点検](coverage.md#五文型の各位置) | *This is a book.* | S・O・C の各位置に入る句と節、名詞句補語と二重目的語の区別 |
| 11（完了） | [関係詞の拡充と省略](README.md#制限用法の関係詞と省略) | *The book Mary read is old.* | *who / which / that* の選択、制限用法で目的格の関係詞を省略できる位置と主格で残す位置 |
| 11（完了） | [接続詞 *that* の省略](README.md#間接疑問文) | *Which book does John know Mary read?* | 平叙補文の標識の有無と長距離の目的語依存。関係詞の省略とは独立に扱う |
| 12（完了） | [不定詞の各用法](README.md#不定詞の各用法) | *I have a book to read.* | 名詞的・形容詞的・副詞的用法、暗黙の主語と *for* で示す主語、目的語の空所、完了・進行・受動の組み合わせ |
| 13 | 分詞の形容詞用法 | *The boy reading a book is John.* | 前置・後置修飾の条件、現在分詞と過去分詞で主要部が担う意味役割 |
| 14 | 動名詞と分詞の区別 | *Reading books is fun.* | 主語・補語になる -ing 節と名詞を修飾する -ing 節、明示した意味上の主語 |
| 15 | 分詞構文と独立分詞構文 | *Weather permitting, we will go.* | 主節と主語を共有する場合と独自の主語を持つ場合、完了・受動の組み合わせ |
| 16 | 知覚・使役構文と判断を表す目的格補語 | *I saw him cross the street.* / *They make Mary see it.* / *Mary finds the book easy.* | 述語による原形・分詞・to 不定詞の選択、目的格、受動化に伴う形の変化、判断を表す *find O C* と *see O as C* |
| 17 | 形式主語と形式目的語 | *I found it difficult to leave.* | 天候・指示・外置の *it* の区別、外置される節と補語の関係 |
| 18 | 仮定法と条件文 | *If I were you, I would leave.* | 条件節と帰結節の時制・法助動詞の組み合わせ、過去と反実仮想の読み |
| 19 | 倒置・強調・分裂文 | *Never have I seen such a thing.* | 否定句前置による倒置、強調の *do*、分裂文の焦点と空所の対応 |

10〜11では主語位置と非主語の空所の区別を共有する。12〜16では補文・名詞修飾・副詞修飾の位置と、
動詞の語形、意味上の主語、残る空所を別々に検査する。17〜19では既存の節と助動詞の規則を組み合わせる。
量化の解釈を関係節や補文に広げる際には、どの節まで量化子の作用域が及ぶかを明記する。

### 10. 間接疑問文を補文として組み立てる（完了）

- **補文選択**　`finite-question` を追加した。*know* には平叙の *that* 節と疑問節の両方、*wonder* には疑問節を選ぶ語義を登録した。*I wonder whether he will come.* と *I wonder if he will come.* を生成・解析し、両形式の問いの内容が一致することを証明した。
- **語順**　*Which book did Mary read?* と *John knows which book Mary read.* で同じ目的語依存を使う。*Does John know which book Mary read?* は主節だけが倒置する。埋め込み節にも *did* を前置すると候補は0件になる。
- **空所と意味**　`polar-clause` には `closed` の VP を要求し、`wh-clause` は内部で依存を完結させる。任意の wh 句と依存について直接疑問文と共通の内容を保持することを [same-wh-content](test/Positive.agda) で示した。これは語順と項の対応の検査であり、答えの集合や節をまたぐ作用域の計算は残っている。

完了時に *whether*、*if*、主語を問う *who*、目的語を問う *which book* の4種類で、
下位節の時制2通り、極性2通り、法助動詞4通り、相4通りを組み合わせ、計256件の綴りと解析結果を両版で確認した。
第10段階の完了時点で [代表例](coverage.md#補文と依存関係) と30件のコンパイル失敗例を検査した。

### 10.5. 基本文法を文型と位置ごとに点検する（完了）

- [対応表](coverage.md#五文型の各位置)に S・V・O・C と句・節の種類ごとの範囲を記した。単独の指示代名詞、名詞句を補語にする SVC・SVOC、目的語だけを取る *persuade* を補った。
- *John is easy to persuade.* の John は説得される側になる。*It is easy to persuade John.* は外置を扱う第17段階で比較する。
- [構文木ビューア](README.md#ブラウザで試す)では解析後の木から文型を求める。名詞句13種類を8か所に入れる104件を `make test-viewer` で検査した。`make test` のコンパイル失敗例は32件になった。
- 文型の表を今後も更新する。特に連結動詞、場所を表す前置詞句の補語、節を主語・補語や二重目的語の後項にする場合は未対応。試した英文のうち後の段階に当たるものは、その段階の対比例として残す。

### 11. 関係詞と補文の接続詞を区別する（完了）

- **関係詞**　先行詞の種類で *who / which* を選び、*that* は両方に使える。主格は省けず、動詞や前置詞の目的語に対応する場合は `contact` を使える。明示した関係詞を省いても同じ項を束縛することを `same-relative-body` で検査した。
- **平叙補文**　*Which book does John know (that) Mary read?* の両形式が同じ内容を問うことを検査した。*Does John know which book Mary read?* は Yes/No 疑問文で、間接疑問節の内部に依存が閉じる。*The book John knows Mary read is old.* では二種類の省略を組み合わせた。
- **失敗時の表示**　未登録の語と既知語の解析失敗を区別し、後者に [解析が止まった位置と期待した形](README.md#解析が止まった位置を読む) を付けた。これは探索した候補の一つについての情報で、英文自体の正誤を断定しない。
- **検査範囲**　[対応表](coverage.md#補文と依存関係)の例に加え、先行詞の種類の不一致と空所をすでに埋めた関係節の構築失敗を検査した。コンパイル失敗例は34件。所有格や非制限用法などは未対応。

### 12. 不定詞を位置と役割で区別する（完了）

- **名詞的用法**　*To read this book is fun.* では不定詞節が単数の主語、*The goal is to read this book.* では補語になる。*To live is to learn.* で両者を組み合わせた。*want / try* の目的語になる不定詞は既存の Control の木を使う。
- **形容詞的用法**　*I have a book to read.* では所有者を読む人とする。*for him* を加えると読む人が変わる。*Mary has a book for John to read.* と *Mary has a book to be read by John.* の意味表示の一致を検査した。名詞が不定詞の主語・動詞の目的語・前置詞の目的語になる場合を分けた。
- **副詞的用法**　移動動詞の後ろの目的を扱う。*John came to see Mary.* と *Who did John come to see?* で主語の共有と目的語の依存を検査した。文頭の目的句や理由・結果の用法は未対応。
- **Tough・Degree**　*John is difficult for Mary to see.* で *see* の主語が Mary、目的語が John になることを検査した。*for her* の格、前置詞の目的語の空所、繰り上げや *too difficult* との組み合わせも検査した。形式主語を使う *It is difficult for Mary to see John.* は第17段階で扱う。
- **検査範囲**　[代表例](coverage.md#補文と依存関係)と38件のコンパイル失敗例を両版で検査した。ビューアでは6か所で相4通りと態2通りを組み合わせた48件を確認した。第13段階では名詞が分詞のどの項に対応するかを不定詞の名詞修飾と比較する。

### 第16段階で確認する使役の対比例

*They make Mary happy.* は形容詞補語、*They make Mary see it.* は原形不定詞を取る。後者では Mary が *see* の主語、*it* が目的語になる。
*They make Mary see.* を扱うときは「分かる」など目的語を明示しない *see* の語義を検討する。*Mary sees it.* と *Mary sees.* も比べて、使役の構文と下位動詞の目的語の要否を独立に検査する。

### 第16段階で確認する判断の表現

- *The book is easy.* と *Mary finds the book easy.* で、単独の形容詞 *easy* が主格補語にも目的格補語にもなることを確認する。後者では Mary が判断する人、the book が評価の対象になる。
- *Mary saw the book.* の「見た」と *Mary saw the book as easy.* の「簡単だとみなした」を別の語義として扱う。判断の読みで *find* は形容詞を直接取り、*see* は *as* を伴う。*Mary saw the book easy.* をこの読みで受理しないことも検査する。
- *Mary finds the book easy to read.* では *the book* が *read* の目的語の空所に対応する。第17段階で *Mary finds it easy to read the book.* と比べて、形式目的語の *it* と *the book* の位置を区別する。

## 規模が大きくなったときの判断

### 語彙を増やす単位

まず既存の語と少数の対照語で各規則を検査する。同じつづりに複数の語義や補語の取り方を許し、
語彙素 `read`、語形 `reads`、読む対象を表す名詞句、その指示対象を別々に扱う。
同じクラスの語を追加する作業が定型化したら、見出し語・不規則活用・語義・フレームを表にして Agda の語彙定義を生成する。
生成した定義にも `--safe` の検査を行う。

### 型を広げるきっかけ

- **補語と空所**　動詞が通常要求する複数の補語と、離れた位置で解釈される空所を分ける。二重目的語を扱う時点では、空所は現在の一つまでとし、複数必要な対比例が出た段階で一般化する。
- **節**　主節か埋め込み節か、何を問うかによって定形の位置を検査する。疑問の意味と倒置の有無を区別する。
- **主語**　Raising は下位の主語要求を共有し、Control は制御項に独自の意味役割を与える。天候の *it* と指示代名詞の *it* を区別し、外置構文を加えるときに形式主語の分類を見直す。
- **意味**　`meaning` と `Literal` の項の対応や選択制限には主要部の代表個体を使う。`scope` は量化された名詞句の限定詞と制限を保ち、変数を束縛する。省略された動作主と一般人をともに `personE` にする近似は、その区別を検査する前に解消する。

### 生成と解析で確かめる性質

`English.Linearize` と `English.Semantics` は同じ構文木を受け取る。`English.Parse` は語形と語彙から構文木の候補を組み立てる。DSL の関数名を分割したり、例文そのものを照合したりしない。

- **健全性**　解析が返した各候補から、入力と同じ語列を生成できる。
- **往復**　対象範囲の木を生成してから解析すると、元の木と同値な候補が少なくとも一つ含まれる。曖昧な文の別の候補も残す。
- **探索範囲**　最初は語列の長さや埋め込みの深さを限定し、再帰で何が小さくなるかを明示する。探索の打ち切りや未知語は、範囲内の全候補を調べて導出が存在しない場合と区別する。

最初は代表例で検査し、規則が固まった範囲から一般の証明へ進む。大文字・句読点・縮約形の扱いと、同値とみなす木の違いを証明ごとに記す。

## 各変更の完了条件

- [ ] 例文と最小対、対象とする読み、自然言語について採用した仮定を記録した。
- [ ] [対応表](coverage.md)に検査できた範囲と未対応の範囲を記録した。
- [ ] [test/Positive.agda](test/Positive.agda) に正文と意味表示を置き、必要な不可能性と、既存の構文との組み合わせを検査した。
- [ ] 統語的に構築できない例と、文は作れても `Literal` が成立しない例を区別した。コンパイル失敗例は [test/negative/](test/negative/) に一件一ファイルで置き、期待する診断を [scripts/test.sh](scripts/test.sh) に登録した。
- [ ] ある Agda の項の型検査が失敗したことと、英文に許される解析が一つもないことを区別して報告した。
- [ ] リポジトリ直下で `bash scripts/test.sh` を実行した。`--safe` を維持し、穴、`postulate`、終了性検査の無効化を使っていない。
