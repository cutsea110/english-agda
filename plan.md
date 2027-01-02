# english-agda の開発計画

## 目標

中学・高校で出会う語彙を中心に、現代標準英語の主要な文法現象を Agda でモデル化する。
ある英文にどんな構造と読みがあり、語順や語形を一つ変えるとどの規則に触れるのかを、例と証明で説明できるようにする。
当面の対象は一文とその中の埋め込み節。方言差、談話全体の照応、比喩や世界知識に基づく容認判断は範囲外とする。

第一期（1〜9）で単文の生成・解析から量化と束縛までの代表例を実装した。
[第二期](#第二期の開発順序)（10〜19）で、節の種類、準動詞の使い分け、語順の変化を中心に統語判断の範囲を広げた。
第20〜26段階で比較構文、感嘆文、複合関係詞と譲歩節、話法、副詞的目的格、同格と名詞の内容節、関係詞の非制限用法・補語の空所・修飾先を扱った。
[第三期](#第三期の開発順序)（27〜33）では語彙の登録方法を見直し、連結動詞、疑問文、準動詞などの検査範囲を広げた。
[第四期](#第四期の開発順序)（34〜）では、主語の共有と明示、命令や疑問の語順、複数の名詞句の結び付きを扱う。
[対応表](coverage.md)で構文木・生成・解析・不適格な例の排除・意味解釈を個別に確認できるようにする。
Raising、Control、Tough、Degree の対比は既存の区別が失われていないかを検査する回帰例として残す。

試作もこのリポジトリの作業ツリーで進める。規則の変更と語彙の一括追加を分け、差分から各変更の理由を追える大きさに保つ。

### 残すものと作り替えるもの

| 現在の設計 | 扱いと理由 |
|---|---|
| [Syntax](src/English/Syntax.agda) の `VP k g` | 主語要求 `k` と非主語の空所 `g` を独立に保つ。`closed` の VP にも主語は必要。疑問文や関係節でもこの区別を使う。 |
| [Lexicon](src/English/Lexicon.agda) の語彙クラスと意味役割 | 既存のクラスとフレームを優先する。語義ごとに取れる補語を記述し、同じ型の語を差し替えても規則が働くようにする。 |
| [Semantics](src/English/Semantics.agda) の `meaning` と `Literal` | 構文木の成立、意味表示、文字どおりの読みの成立を別々に検査する。意味的に奇妙な文も構築可能に保つ。 |
| [Nominal](src/English/Nominal.agda) の `NounPhrase` と [Features](src/English/Features.agda) の `Entity` | 名詞句の構造と指示対象を分離した。[Syntax](src/English/Syntax.agda) で `NounPhrase` に `RelativeClause` などを渡し、普通名詞句の主要部と関係節の条件を保持する。 |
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
| 13（完了） | [分詞の形容詞用法](README.md#分詞による名詞修飾) | *The boy reading a book is John.* | 前置・後置修飾の条件、現在分詞と過去分詞で主要部が担う意味役割 |
| 14（完了） | [動名詞と分詞の区別](README.md#動名詞と分詞の見分け方) | *Reading books is fun.* | 主語・補語になる -ing 節と名詞を修飾する -ing 節、明示した意味上の主語 |
| 14 追加（完了） | [主語を説明する二次述語](README.md#主語を説明する二次述語) | *She came home a famous singer.* / *Tom left his office tired.* | 移動の際の主語の状態・身分を表す付加詞、目的格補語との区別 |
| 14.5（完了） | [短縮形](README.md#短縮形を展開する) | *I'll read this book.* / *I've read this book.* / *He's reading a book.* | 主語と助動詞の短縮、*'s* の *is / has* の判別、否定短縮形、元の綴りと展開形の表示 |
| 15（完了） | [分詞構文と独立分詞構文](README.md#分詞構文と独立分詞構文) | *Weather permitting, we will go.* | 主節と主語を共有する場合と独自の主語を持つ場合、完了・受動の組み合わせ |
| 16（完了） | [知覚・使役構文](README.md#知覚と使役の目的格補語)、[判断を表す目的格補語](README.md#判断を表す-find-と-see-as)と [ECM](README.md#ecm-と定形補文) | *I saw him cross the street.* / *They make Mary see it.* / *Mary finds the book easy.* | 述語による原形・分詞・to 不定詞の選択、目的格、受動化に伴う形の変化、判断を表す *find O C* と *see O as C* |
| 17（完了） | [形式主語と形式目的語](README.md#形式主語と形式目的語) | *I found it difficult to leave.* | 天候・指示・外置の *it* の区別、外置される節と補語の関係 |
| 17.5（完了） | [法助動詞と準助動詞](README.md#法助動詞と準助動詞) | *Mary should have left.* | 語形と時の解釈、義務・推量・許可などの読み、否定の作用域 |
| 18（完了） | [仮定法と条件文](README.md#仮定法と条件文) | *If I were you, I would leave.* | 条件節と帰結節の時制・法助動詞の組み合わせ、過去と反実仮想の読み |
| 18.5（完了） | [程度表現と冠詞の位置](README.md#程度表現と冠詞の位置) | *old enough to read this book* / *too difficult a book* / *such a good book* | 程度と不定詞の主語、形容詞・冠詞・名詞の語順、数と可算性 |
| 19（完了） | [倒置・強調・分裂文](README.md#倒置強調分裂文) | *Never have I seen such a thing.* | 否定句前置による倒置、強調の *do*、分裂文の焦点と空所の対応 |
| 20（完了） | [原級・比較級・最上級](README.md#副詞と形容詞の比較) | *John is the oldest boy in this class.* | 形容詞・副詞の語形、比較の基準と範囲、比較節の省略 |
| 21（完了） | [感嘆文](README.md#感嘆文と程度を尋ねる疑問文) | *What a good book this is!* / *How good this book is!* | 文頭に出る句の種類、主語と定形動詞の順序、感嘆符 |
| 22（完了） | [複合関係詞と譲歩節](README.md#複合関係詞と譲歩節) | *I will read whatever you recommend.* | 名詞句としての働き、節内の空所、時・場所・様態と譲歩の読み |
| 23（完了） | [直接話法と間接話法](README.md#直接話法と間接話法) | *Mary said, "I am happy."* / *Mary said that she was happy.* | 引用の境界、発話者と指示対象、時制、疑問・命令の伝達 |
| 24（完了） | [副詞的目的格と数量句](README.md#副詞的目的格と数量句) | *Mary reads a book every day.* | 時・期間・距離・程度を表す名詞句の修飾先と、動詞が要求する項の区別 |
| 25（完了） | [同格と名詞の内容節](README.md#同格と名詞の内容節) | *my friend John* / *the news that Mary left* | 同じものを指す名詞句、名詞の内容を表す節と関係節の区別 |
| 26（完了） | [関係詞の非制限用法・補語の空所・修飾先](README.md#非制限用法と先行詞) | *John, who lives here, is a teacher.* | 補足の範囲、出来事を受ける *which*、主格補語になる *that* と省略、前置詞句と関係節のまとまり |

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
- *John is easy to persuade.* の John は説得される側になる。*It is easy to persuade John.* と同じ意味役割になることを第17段階で確認した。
- [構文木ビューア](README.md#ブラウザで試す)では解析後の木から文型を求める。名詞句13種類を8か所に入れる104件を `make test-viewer` で検査した。`make test` のコンパイル失敗例は32件になった。
- 文型の表を今後も更新する。連結動詞は第28段階で *become* と *look* を追加した。場所を表す前置詞句の補語、節を主語・補語にする場合は引き続き検討する。二重目的語の後項の平叙節は第23段階で扱った。試した英文のうち後の段階に当たるものは、その段階の対比例として残す。

### 11. 関係詞と補文の接続詞を区別する（完了）

- **関係詞**　先行詞の種類で *who / which* を選び、*that* は両方に使える。主格は省けず、動詞や前置詞の目的語に対応する場合は `contact` を使える。明示した関係詞を省いても同じ項を束縛することを `same-relative-body` で検査した。
- **平叙補文**　*Which book does John know (that) Mary read?* の両形式が同じ内容を問うことを検査した。*Does John know which book Mary read?* は Yes/No 疑問文で、間接疑問節の内部に依存が閉じる。*The book John knows Mary read is old.* では二種類の省略を組み合わせた。
- **失敗時の表示**　未登録の語と既知語の解析失敗を区別し、後者に [解析が止まった位置と期待した形](README.md#解析が止まった位置を読む) を付けた。これは探索した候補の一つについての情報で、英文自体の正誤を断定しない。
- **検査範囲**　[対応表](coverage.md#補文と依存関係)の例に加え、先行詞の種類の不一致と空所をすでに埋めた関係節の構築失敗を検査した。コンパイル失敗例は34件。所有格や非制限用法などは未対応。

### 12. 不定詞を位置と役割で区別する（完了）

- **名詞的用法**　*To read this book is fun.* では不定詞節が単数の主語、*The goal is to read this book.* では補語になる。*To live is to learn.* で両者を組み合わせた。*want / try* の目的語になる不定詞は既存の Control の木を使う。
- **形容詞的用法**　*I have a book to read.* では所有者を読む人とする。*for him* を加えると読む人が変わる。*Mary has a book for John to read.* と *Mary has a book to be read by John.* の意味表示の一致を検査した。名詞が不定詞の主語・動詞の目的語・前置詞の目的語になる場合を分けた。
- **副詞的用法**　移動動詞の後ろの目的を扱う。*John came to see Mary.* と *Who did John come to see?* で主語の共有と目的語の依存を検査した。文頭の目的句は第33段階で追加した。理由・結果の用法は未対応。
- **Tough・Degree**　*John is difficult for Mary to see.* で *see* の主語が Mary、目的語が John になることを検査した。*for her* の格、前置詞の目的語の空所、繰り上げや *too difficult* との組み合わせも検査した。形式主語を使う *It is difficult for Mary to see John.* は第17段階で加えた。
- **検査範囲**　[代表例](coverage.md#補文と依存関係)と38件のコンパイル失敗例を両版で検査した。ビューアでは6か所で相4通りと態2通りを組み合わせた48件を確認した。第13段階では名詞が分詞のどの項に対応するかを不定詞の名詞修飾と比較する。

### 13. 分詞と名詞の関係を調べる（完了）

- **位置と形**　前置は語彙で許可した単独の分詞に限る。後置では *the boy reading a book* と *the book written by Mary* の目的語や動作主を含めて解析する。*The boy is reading a book.* の進行形と区別した。
- **項の対応**　名詞が分詞の主語になる。受動では動作を受ける側になる。*a fallen tree* では自動詞の主語になる。関係節や不定詞節と共有する項の対応も [Positive.agda](test/Positive.agda) で検査した。
- **組み合わせ**　主節の数の一致、分詞句内の再帰形、完了・受動、Tough 構文との組み合わせを検査した。名詞句16種類を8か所に置く128件をビューアで確認し、コンパイル失敗例は41件になった。

### 14. 動名詞と分詞を文中での働きから区別する（完了）

- *Reading books is fun.* と *My hobby is reading books.* は SVC、*John is reading books.* は進行形の SVO。*The boy reading books is John.* では *reading books* が *boy* を修飾する。内部の項の対応を `same-ing-roles` で検査した。
- *John does not mind his / him reading books.* は所有格でも目的格でも読む人が同じ。*Her reading books is fun.* は格を区別した2件の木になる。*try* の動名詞では上位の主語を引き継ぐ。
- 主語・補語に置く動名詞節と、意味上の主語を明示する動名詞補文は閉じた VP を要求する。単純・完了と能動・受動を組み合わせた4形を6か所に置き、ビューアで検査した。

### 第14段階の追加　主語を説明する二次述語（完了）

- 移動動詞の VP に付く二次述語は主語を共有する。*She came home a famous singer.* の SV と *Tom left his office tired.* の SVO で、付加詞を外したときの文型を保つ。*Tom made Mary tired.* は目的格補語を持つ SVOC として区別する。
- *Which office did Tom leave tired?* の目的語に空所があっても、疲れていたのは Tom。*his office* の所有者は文脈で決める。指示対象を持たない天候の *it* にこの付加詞は使えない。第14段階と合わせてコンパイル失敗例は47件になった。
- 今後は *Mary ate the apple raw.* など目的語を説明する付加詞や、結果状態を導く構文を、動詞が選ぶ目的格補語と比べる。第16段階の使役・知覚・判断の分析でもこの区別を使う。

### 14.5. 短縮形を展開して読みを比べる（完了）

| 入力 | 展開した英文 | 判定の手掛かり |
|---|---|---|
| *I'll read this book.* | *I will read this book.* | *will* の後は原形 |
| *I've read this book.* | *I have read this book.* | 完了の *have* の後は過去分詞 |
| *He's happy.* | *He is happy.* | 形容詞補語を取る *be* |
| *He's reading a book.* | *He is reading a book.* | 進行の *be* の後は現在分詞 |
| *He's read this book.* | *He has read this book.* | 完了の *has* と、目的語を取る *read* |

- *'m / 're / 's / 've / 'll* を定形の位置で照合し、主語との一致・助動詞の語形選択・動詞の項を検査した。*He's left.* は *He is left.* と *He has left.* の両方の候補を残す。*John's reading books is fun.* の所有格も区別した。
- *can't / won't* などの否定短縮形を扱い、*Which book doesn't John read?* や *Aren't I tired?* で倒置と *not* の位置を検査した。*I'd* の *had / would* は第18段階で条件文と合わせて検査した。
- 直線と曲線のアポストロフィで35組の短縮形と展開形をビューアで照合した。元の綴りの再生成、展開前後の構文・意味・作用域の一致、入力語に対応する失敗位置を検査した。コンパイル失敗例は48件になった。

### 15. 分詞構文と独立分詞構文（完了）

- *Having read this book, Mary left.* に *John* を補った *John having read this book, Mary left.* と比べ、読者だけが変わることを検査した。分詞節の再帰形もその節の主語に合わせる。
- 名詞の後置修飾と分詞構文で `Participle` を共用した。*Weather permitting, we will go.* の *weather* は不可算名詞で、*It raining, Mary left.* の形式主語 *it* と区別する。
- 分詞節の否定と完了を意味表示に残し、前置と後置で解釈が一致することを証明した。時・理由・条件の区別、*with* を伴う独立構文や文中への挿入は今後の課題とする。
- ビューアでは分詞の5形に主語の共有・独立、肯定・否定、前置・後置を組み合わせた40件を検査した。Agda 両版でコンパイル失敗例は51件になった。

### 16. 知覚と使役の補語を選ぶ（完了）

- *I saw him cross the street.* と *I saw him crossing the street.* を比較した。受動形で原形は *to cross* に変わり、現在分詞は *crossing* のまま残る。*I saw the boy reading a book.* は補語の SVOC と後置修飾の SVO の両方を返す。
- *see / hear / make / let / have* について、分詞補語と受動化の可否を語義ごとに指定した。*I had it fixed by John.* で *it* が修理の対象、John が動作主になることも検査した。
- *They make Mary happy.* は形容詞補語、*They make Mary see it.* は原形不定詞を取る。*Mary sees.* と *They make Mary see.* のために「分かる」という自動詞の語義を加えた。*Which book did they make Mary read?* と *Which book was Mary made to read?* の目的語の空所も検査した。

### 第16段階の判断の表現（完了）

- *The book is easy.* と *Mary finds the book easy.* で、単独の形容詞 *easy* が主格補語にも目的格補語にもなることを確認した。後者では Mary が判断する人、the book が評価の対象になる。
- *Mary saw the book.* の「見た」と *Mary saw the book as easy.* の「簡単だとみなした」を別の語義として扱う。判断の読みで *find* は形容詞を直接取り、*see* は *as* を伴う。*Mary saw the book easy.* では *as* が必要な箇所を示す。
- *Mary finds the book easy to read.* では *the book* が *read* の目的語の空所に対応する。第17段階の *Mary finds it easy to read the book.* では、形式目的語の *it* を置き、*the book* を不定詞節の中に残す。

### 第16段階の ECM（例外的格付与、完了）

- *I believe him to be a teacher.* と *I believe him to have read the book.* は既存の Object Raising で解析できる。*him* は目的格を取り、意味上は下位の述語の主語になる。*he* に替えた場合の拒否と診断も検査した。
- *Mary believes there to be a problem.* と *Mary expects it to rain.* で、上位動詞が下位主語に独自の意味役割を与えないことを確かめた。目的語に役割を与える *persuade* と区別した。
- 受動の *He is believed to be a teacher.* と *He is believed to have read the book.* を加え、主格と主節の一致、下位の意味役割の保存を検査した。定形補文の *I believe (that) he is a teacher.* は別のフレームとして扱い、主語の格を比べた。
- [Positive.agda](test/Positive.agda) の `ecm-voice` と `event-voice` で、上位の主語を *by* 句に移した受動文との意味表示の一致を証明した。ビューアでは5動詞を8つの環境で検査した。コンパイル失敗例は56件になった。

### 第17段階の形式主語と形式目的語（完了）

- **外置と Tough**　*It is difficult for Mary to read the book.* では *read* の目的語を不定詞節内で満たす。*The book is difficult for Mary to read.* と *For Mary to read the book is difficult.* との対応を [Positive.agda](test/Positive.agda) の `tough-extraposition` と `to-extraposition` で一般化し、意味表示の一致を証明した。
- **補文の選択**　*It is clear (that) Mary reads the book.* の定形節を扱い、*It is difficult that Mary reads the book.* では *difficult* が取る不定詞節を案内する。*It is difficult to believe that Mary reads the book.* の *that* 節は *believe* が選ぶ。
- **形式目的語**　*find / make* に外置の枠を登録した。*I found it difficult to leave.* では、形式目的語の *it* と、立ち去る場所を指す *it* の2通りの解析と意味役割を検査した。ビューアで候補を切り替えられる。
- **検査**　[対応表](coverage.md#補文と依存関係)に外置の疑問文、再帰代名詞、意味の選択制限を加えた。コンパイル失敗例は60件になり、ビューアでは不定詞8形を9か所で検査した。

### 17.5. 法助動詞と準助動詞

- **語順と動詞の形**　*must / shall / should / ought to* と *have to / be able to* を加えた。*Should Mary leave?* と *Does Mary have to leave?* の倒置を比べ、*need / dare* は助動詞と一般動詞の両用法を検査した。助動詞の *need / dare* は否定と倒置の環境を対象にした。
- **時と用法**　[Modals](src/English/Modals.agda) で過去の能力と控えめな可能性・依頼を区別した。*Mary should have left.* では後悔・非難と予想の読みが一つの構文木に対応する。ビューアでも構文の候補数と用法の候補を分けて表示した。
- **否定**　*must not leave* の禁止、*need not leave / do not have to leave* の不要、*may not leave* の可能性と許可の読みを [作用域の式](README.md#否定と法助動詞)で比較した。
- **検査**　追加した法助動詞6語に完了・進行・受動の組み合わせ8通りと肯定・否定の平叙文・疑問文を掛け合わせ、192件をビューアで検査した。否定短縮形6種を加え、コンパイル失敗例は64件になった。
- **今後**　重ねた準助動詞の作用域、否定語を含む主語と *need / dare*、文脈に応じた読みの絞り込みを残す。第23段階で時制の一致と *will / would* などの対応を扱った。

### 18. 仮定法と条件文

- **条件と帰結**　[Conditionals](src/English/Conditionals.agda) で両節の時を独立に求めた。仮定法過去・過去完了に加え、混合仮定法を両方向で検査した。*If Mary left, John would leave.* は一つの木に仮定と過去の習慣の読みを付けた。
- **仮定法の *were***　*If I were you, I would leave.* と逆順の *I would leave if I were you.* に同じ解釈を与える。条件節の *be* だけを変え、再帰代名詞の一致と両節の意味役割を保った。通常の過去形で *were* になる場合は木を重複させない。
- **検査**　条件と帰結の時を各2通り、帰結節の法助動詞を4通り、節の順序を2通りに変えた32件をビューアで検査した。一般動詞、完了形、*because* 節、帰結節の *will* に対して `were-if` を使えない例を追加し、コンパイル失敗例は68件になった。
- **今後**　*wish* の補文、提案・要求を表す動詞の後の原形、*if* を省いた *Were I … / Had I … / Should I …*、意志を表す *will* を含む条件節の読み分けを残す。

#### 短縮形 *'d*

- *I'd left.* は *I had left.*（過去完了）、*I'd leave.* は *I would leave.*（法助動詞＋原形）に展開する。*I'd have left.* の *would have* も完了と組み合わせて検査した。
- *I'd read the book.* は *I had read the book.* と *I would read the book.* の両方を返す。*read* は過去分詞と原形が同じ綴りで発音が異なる。ビューアで2つの構文木と展開形を切り替え、`I'd` と `I’d` の元の綴りも復元する。

### 18.5. 程度表現と冠詞の位置

- *John is too young to read this book.* と *John is old enough to read this book.* で、形容詞の前の *too* と後ろの *enough* を比較した。*The book is easy enough for Mary to read.* では Mary が読む人、本が読む対象になる。*John has enough books to read.* の *enough* は名詞の前に置く。
- *such a good book / what a good book*、*so good a book / as good a book as this one / too difficult a book* の語順を比較した。*a / an* は直後の発音に合わせた。*such good books / such good news* で数と可算性も検査した。
- *all the books / both the books / half the book* では定冠詞の前の語と名詞の単複、主語と動詞の一致を検査した。*no books / no such book* と、比較表現を修飾する *no taller than Mary / no less a scientist than John* の *no* を分けた。
- `parse-front-degree` で *what a good book / how difficult a problem / however difficult a problem* を通常の名詞句とは別に解析した。ビューアでも文末記号なしで句を確認できる。第21段階で感嘆文、第22段階で譲歩節に組み込んだ。
- **検査**　名詞句27種類を8か所に置く216件をビューアで検査した。*enough* と *both* の単複、冠詞と可算性、不定詞内の空所に関するコンパイル失敗例を加え、合計72件になった。

### 19. 倒置・強調・分裂文

- **倒置**　*I have never seen such a thing.* と *Never have I seen such a thing.* で平叙文の意味表示が一致することを示した。*Rarely can Mary leave.* では疑問文の依頼の読みを出さない。*Mary need never leave.* と *Never need Mary leave.* ではどちらの語順でも助動詞の *need* を認める。
- **強調**　*John reads this book.* と *John does read this book.* は同じ構文木を使い、`ClauseForm` で強調を表した。*do / does / did* の一致と一般動詞の原形を検査し、命題と作用域が保たれることを示した。
- **分裂文**　*It was Mary who saw John.* と *It was Mary that John saw.* で焦点の意味役割を比べた。前置詞の目的語、補文内の目的語、標識の省略、後続節の主語と動詞の一致も検査した。*It was the book that Mary read.* は分裂文と関係節を含む文の両方を表示する。
- **検査**　否定の副詞句4種類、動詞・助動詞の組み合わせ8種類、語順2通りの計64件をビューアで検査した。主語要求と空所の混同、焦点と *who* の不一致、強調の *do* と *be* の併用、否定の重複などのコンパイル失敗例を加え、合計78件になった。
- **今後**　*not only* や *only then* の前置、場所句による倒置、副詞句を焦点にする分裂文、疑似分裂文に広げる。

### 20〜22. 比較・感嘆・複合関係詞

#### 20. 原級・比較級・最上級

- **語形と語順**　[形容詞と副詞の比較](README.md#副詞と形容詞の比較)を *not as ... as / less ... than*、*good / better / best*、*fast / faster / fastest*、*more carefully* などに広げた。*much older / two years older / twice as old* で強調・差・倍率を区別した。
- **最上級と数**　*the oldest boy in this class / the oldest of the three* で比較範囲を示した。*One of the oldest books is red.* では集合の名詞が複数形、句全体が単数になる。
- **数量と省略**　*more / fewer / less / as many / as much* と名詞の可算性を検査した。*John reads more books than Mary does.* では比較節で省略された動詞と名詞を復元し、二つの主語がそれぞれ読み手になることを示した。
- **反復と相関比較**　*more and more difficult* と *The more I read, the more I learn.* を区別した。後者では *read* の現在形と過去形の両方の構文木を保ち、ビューアで発音も示した。
- **検査**　形容詞16語を5通りの構造で、数量表現6種類を比較節の主語・時制3通りで検査した。可算性、集合と句全体の数、相関比較の空所についてコンパイル失敗例を6件追加し、合計84件になった。
- **今後**　差と倍率を表す数詞や単位、任意の集合を表す前置詞句、動詞句を明示する比較節、法助動詞や完了形を含む比較節に広げる。

#### 21. 感嘆文

- **句と節**　[感嘆文と程度を尋ねる疑問文](README.md#感嘆文と程度を尋ねる疑問文)で第18.5段階の句を使い、名詞句・形容詞句の補語、直接目的語、様態副詞を区別した。*What a good book it is!* と *What a good book it is.* はどちらも *It is a good book.* の補語に対応し、入力した文末記号を復元する。
- **語順**　*How difficult a problem it is!* と *How difficult a problem is it?* では、前置した句に続く主語と *be* の順序が異なる。*I know how difficult it is.* は倒置しない間接疑問文として扱った。
- **短い表現**　*What beautiful flowers!*、*What good news!*、*How beautiful!* のような句だけの感嘆には、時制や主語を補わない。文末記号なしの句の解析も残した。
- **自動詞の追加**　*How carefully she reads!* の *read* を読書の活動を表す自動詞としても登録した。*It is difficult for Mary to read.* の指示代名詞と形式主語、*The more I read, the more I learn.* の時制と *more* の役割の違いを、解析とビューアの両方で確認した。
- **検査**　可算性、句の種類、目的語の空所についてコンパイル失敗例を6件追加し、合計90件になった。Agda 2.6.4.3 と 2.9.0 で検査し、ビューアで短縮形と文末記号も確認した。
- **今後**　補語の前置で完了形や法助動詞を伴う場合、口語の倒置、埋め込み節が感嘆を表す読み、平叙文に感嘆符を付ける形は未対応。

#### 22. 複合関係詞と譲歩節

- **節の内と外**　[自由関係節](README.md#複合関係詞と譲歩節)を名詞句として扱った。*Whoever comes first wins.* と *Whoever Mary sees wins.* では、節全体はどちらも主語で、節内の *whoever* が主語から目的語に変わる。*I will read whatever you recommend.* と *I will read whichever book you choose.* は節全体が目的語になり、*you* の数に応じた候補が残る。
- **譲歩節**　*Whatever happens, I will stay.* と *No matter what happens, I will stay.* の意味表示が一致することを、名詞型の譲歩節について証明した。譲歩節内の空所は主節の目的語を補えない。
- **時・場所・様態・程度**　*whenever / wherever / however* の副詞節では譲歩の読みも表示する。*However difficult a problem he faces, he never gives up.* と *No matter how ...* では、前置した名詞句と *faces* の目的語の対応、主節の *never* の語順を検査した。
- **検査**　自由関係節を加えた名詞句30種類を8か所で検査した。コンパイル失敗例は7件追加し、合計97件を Agda 2.6.4.3 と 2.9.0 で確認した。
- **今後**　*whichever* 単独、*whomever*、*whatever* ＋名詞、文脈による読みの選択、節をまたぐ量化を残す。

### 23〜26. 話法・名詞句の働き・補足情報

#### 23. 直接話法と間接話法

- **発話者と指示対象**　[直接話法と間接話法](README.md#直接話法と間接話法)で引用符、句読点、短縮を復元した。*Mary said to John, "I see you."* の *I / you* は引用内で Mary と John を指す。*Mary said (that) she was happy.* の *she* には文脈で指示対象を与える。
- **時制と指示**　[Speech](src/English/Speech.agda) で時制の一致と時制を保つ読みを区別した。*here / now* の基準は別々に変更できる。*Mary said that she was there then.* では *then* の修飾先を2通り検査した。
- **質問・命令・依頼**　*Mary asked, "Did John leave?"* と *Mary asked whether John had left.* で倒置と間接疑問の語順を比べた。*Mary told John to leave.* と *Mary asked John to leave.* では、目的語 John が *leave* の意味上の主語になる。
- **検査**　引用内の空所、伝達動詞と発話の種類、目的節の空所、受け手としての虚辞の排除についてコンパイル失敗例を5件追加し、合計102件になった。
- **今後**　否定命令を第35段階で扱った。引用を先に置く形、入れ子、*ask ＋ 人 ＋ 間接疑問文*、一般の代名詞の出現ごとの指示、文脈による時制の候補の絞り込みを残す。

##### 電話の *call* と、目的を表す *to tell*（完了）

[電話の相手と伝える相手](README.md#電話の相手と伝える相手)を別々の枝で表示した。次の2文は短縮した形と展開した形の両方を検査した。

| 英文 | 主節 | 目的を表す不定詞節 |
|---|---|---|
| *I called to tell him that I couldn't go to the party.* | SV。電話の相手は明示されていない | *tell* の相手が *him* |
| *I called him to tell him that I couldn't go to the party.* | SVO。*call* の相手が最初の *him* | *tell* の相手が二つ目の *him* |

- 電話の *call* と命名の *They call him Ben.*（SVOC）を区別した。電話の相手が未指定でも目的語の空所は作らない。
- どちらも *tell* の意味上の主語は *I*。*tell ＋ 人 ＋ that 節*、*couldn't*、*go to ＋ 場所・行事* を組み合わせ、*I told him to go.* の目的語コントロールと比べた。
- 主節と目的の不定詞節を別の文脈で解釈し、二つの *him* に異なる指示対象を与えられることを証明した。*I called Mary to tell him …* でも二つの役割は独立する。

#### 24. 副詞的目的格と数量句（完了）

- **修飾と目的語**　*Mary reads a book every day.* と *Which book does Mary read every day?* で、頻度を表す修飾語を加えても目的語やその空所が保たれることを検査した。*Mary reads every day.* では自動詞・他動詞の二つの木と、文字どおりに解釈できる条件を比べた。
- **数量と修飾先**　*John slept (for) three hours.* の期間、*John walked three miles.* の距離、*The river is ten meters wide.* の程度、*two years older* の差を扱った。価格の *cost* には金額を必須とする用法を設けた。
- **検査**　単位の種類と数、形容詞や移動動詞との組み合わせ、空所の保持を検査した。コンパイル失敗例は7件追加し、合計109件になった。
- **今後**　数字表記、不定冠詞を使う *an hour / a mile*、*last week / next year* などの時点、*how much* による金額の疑問文を残す。期間の *how long* と移動距離の *how far* は第29段階で扱った。

#### 25. 同格と名詞の内容節（完了）

- **同一指示とコンマ**　*My friend John lives here.* と *John, my brother, lives here.* で、名前で特定する読みと説明を補足する読みを区別した。名前を補足する語順、目的語の後ろの補足、文中と文末のコンマ、主語と再帰代名詞の同一指示も検査した。
- **内容節と関係節**　*the news that Mary heard* の目的語の空所と、*the news that Mary heard it* の空所のない節を比べた。*the news that Mary left* では *leave* の自他に応じた二つの構文木を残し、意味上の選択制限を別に検査した。内容節は *news / fact / idea*、接続詞の省略は *fact* で扱った。
- **検査と表示**　名詞の選択、空所、接続詞の省略、人名と可算性についてコンパイル失敗例を5件追加し、合計114件になった。ビューアの[例文集](viewer/examples.mjs)を文法の章ごとに整理した。
- **今後**　複数の名詞句や代名詞を含む同格、複数の補足の入れ子、内容節の語彙拡張と文体による省略条件を残す。

#### 26. 関係詞の非制限用法・補語の空所・修飾先（完了）

- **先行詞の範囲**　*The students who read the book passed.* と *The students, who read the book, passed.* で学生を絞る読みと補足の読みを分けた。*John, whom Mary knows, lives here.* ではコンマの位置、*that* への置換と省略を検査した。*Mary saw the book, which surprised John.* では本と出来事全体を受ける2通りを残した。
- **主格補語 C**　*He is not the man (that) he was.* の be の補語を、*the man (that) he saw* の目的語、*the man that saw him* の主語と区別した。主語の省略と補語が埋まっている形を退け、内容節は前段階の検査を維持した。
- **修飾先**　*I talked to the sister of the teacher who lives here.* では先生と姉妹の一人の両方が *lives* の主語になり得る。*sisters* なら *live / lives* の一致で修飾先が決まる。*here* は *talked* と *live(s)* のどちらにも付くので、単数の例で4件、複数の各例で2件を検査した。

  ```text
  to [the sister [of [the teacher [who lives here]]]]   ← 先生がここに住む
  to [[the sister [of the teacher]] [who lives here]]   ← 姉妹の一人がここに住む
  ```

- **前置される範囲**　*the house in which John lives* と *the house John lives in* の意味表示が一致する。*the house on the roof of which John stood* で前置した句をひとまとまりで表示し、元の *John stood on the roof of the house.* と場所の対応を検査した。
- **検査と表示**　*whose* ＋主語の中心名詞、場所の *where* と時の *when* も追加した。型検査の失敗例は6件追加して合計120件。ビューアでは「関係詞」の章から例文を選び、修飾先と空所を比較できる。
- **今後**　*whose* を含む目的語は第30段階で扱った。*why*、複数の関係節の重なり、補文を越える補語の空所、前置詞句のさらに深い入れ子、談話や量化を含む解釈を残す。

## 第三期の開発順序

[対応表の未対応項目](coverage.md#未対応の境界)をもとに、複数の構文で使う語彙と、基本文を少し変えたときに残る穴を優先する。
第27〜33段階では、語彙の登録方法を品詞ごとに見直しながら、各項目の対比を検査した。

| 段階 | 取り組む項目 | まず比べる例 | 検査の要点 |
|---|---|---|---|
| 27（完了） | [一般形容詞の登録](README.md#一般形容詞を追加する) | *Tom came home hungry.* / *Tom is hungrier than Mary.* | 1語の登録から語形、二次述語、数量との結び付き、意味上の条件を取り出す |
| 28（完了） | [be 以外の連結動詞](README.md#連結動詞と主格補語) | *Mary became a teacher.* / *Mary looks happy.* / *Mary looks at John.* | SVC の名詞句と形容詞句、前置詞を選ぶ別の用法、主語の共有、疑問・否定の do |
| 29（完了） | [疑問副詞と数量の疑問文](README.md#疑問副詞と数量の疑問文) | *Where does John live?* / *I know where John lives.* / *How long did John sleep?* | 主節と埋め込み節の語順、場所・時・理由・様態、期間と距離の区別。関係副詞との対比を残す |
| 30（完了） | [所有格と前置詞を伴う疑問句](README.md#所有格と前置詞を伴う疑問句) | *Whose book did Mary read?* / *To whom did Mary talk?* / *Who did Mary talk to?* | wh 句全体の役割と内部の格、前置・残置、*the man whose book Mary read* への応用 |
| 31（完了） | [動詞の語義と補語の登録](README.md#動詞の語義と補語を登録する) | *I called.* / *I called him.* / *I called him to tell him …* | 語形を共有する複数の結合価と、目的を表す付加詞を分ける。まず既存の *call / leave / read* で移行を検査する |
| 32（完了） | [句動詞と前置詞を取る動詞](README.md#句動詞と前置詞を取る動詞) | *Mary picked up the book.* / *Mary picked it up.* / *Mary looked at it.* | 名詞句と代名詞での語順、目的語の空所、受動化、前置詞を伴う疑問文と関係節 |
| 33（完了） | [準動詞の否定と修飾位置](README.md#準動詞の否定と目的句の位置) | *John tried not to leave.* / *John did not try to leave.* / *To see Mary, John came home.* | 否定の作用域、目的句の前置、主語を制御する項と明示された主語の区別 |

### 27. 一般形容詞の登録（完了）

- **登録箇所**　[Adjectives](src/English/Adjectives.agda) に一般形容詞の識別子と語義ごとのレコードを集めた。比較変化、意味役割と選択制限、描写的二次述語、年齢・長さの数量表現を各語で明示する。用法の未判断と、対象外とした判断を区別する。
- **集約**　[Inventory](src/English/Inventory.agda) が型検査時に識別子を列挙し、[Lexicon](src/English/Lexicon.agda) が各語の情報から二次述語と数量表現の候補を作る。*younger* は年齢差に限り、*old* は年齢そのものにも使う。許可の根拠は木の構築にも必要になる。
- **検査**　既存の18語を移し、*hungry* を1語追加した。主語の状態、名詞修飾、比較級、最上級の往復と、*This book came home hungry.* の統語と意味の区別を検査した。ビューアでは一般形容詞19語を各8か所で試し、副詞の *fast* のような同形語の読みも確認する。許可のない二次述語の型検査失敗例を2件追加し、合計122件になった。
- **未知語の探索**　未知語を含む文を続けて入力すると、JavaScript 版で語彙検索中にスタックがあふれる場合があった。限定詞ごとの名詞句や時制別の動詞の語形などに分けて検索し、複数の表現をまたぐ未知語の診断をビューアで検査した。
- **今後**　Tough・外置・Raising・Control など、特定の補文や空所を要求する形容詞は引き続き別の型で表す。語形を共有する場合にも、それぞれの主語要求と結合価を保って段階的にまとめる。

### 28. be 以外の連結動詞（完了）

- **補語と主語**　*Mary became a teacher.* と *Mary looks happy.* の補語はどちらも Mary を説明する。意味表示では変化と見え方を区別する。*This book became a teacher.* で統語と文字どおりの解釈を分けて検査した。
- **活用と語順**　`linkFrame` に活用と補語選択を登録した。*Does Mary look happy?*、*Mary does not look happy.*、*Did Mary become a teacher?* で一般動詞の語順を検査し、完了形と進行形も往復させた。
- **前置詞の目的語**　*Mary looks at John.* は *look* の活用を共有する別の用法。*Who does Mary look at?* では *at* の目的語が空所になる。ビューアでこの対応と主格補語の意味上の主語を表示する。
- **範囲**　一般形容詞19語を *become* と *look* の補語にも置き、各10か所で検査する。型検査の失敗例は2件追加し、合計124件。*look like*、比較級の補語、ほかの連結動詞を残す。第32段階では *look at* を、目的語の位置を変えられる句動詞の対比例として使う。

### 29. 疑問副詞と数量の疑問文（完了）

- **語順と意味**　*Where does John live?*、*I know where John lives.*、*Does Mary know where John lives?* を比較した。直接疑問・間接疑問・直接話法が `AdverbBody` を共有する。*the house where John lives* の関係副詞は先行詞と結び付く。
- **問いの内容**　場所・時・理由・様態・期間・移動距離を区別する。*How long did John walk?* と *How far did John walk?* はともに SV。後者には距離の数量句と同じ動詞の条件がある。*Where is John?* では *where* が補語になる。
- **検査と表示**　目的語が欠けた動詞句、距離を取れない *sleep*、*why* を *be* の補語にする木を型検査の失敗例に加え、合計127件。ビューアでは語順と問いの対応先を表示し、*Where's John?* と *Where's John been?* の短縮形を展開する。
- **組み合わせ**　6種類の疑問句それぞれに時制・主語・否定・相・法助動詞を変えた10通りを用意し、直接疑問、間接疑問、主節も疑問文の形、引用、倒置が不足する例と余分な例の計360件を JavaScript 版で確認した。
- **今後**　物の長さ、金額を尋ねる表現や補文を越える副詞の依存を残す。所有格と前置詞を伴う疑問句は第30段階、個数と量は第36段階で扱った。

### 30. 所有格と前置詞を伴う疑問句（完了）

- **所有者と名詞句の役割**　*Whose book did Mary read?* で尋ねるのは持ち主で、読む対象は本。*Whose brothers live here?* では *brothers* に数を合わせる。*the man whose book Mary read* と *John, whose book Mary read, …* でも同じ名詞句と空所の対応を使った。
- **前置詞の位置**　*To whom did Mary talk?*、*Who did Mary talk to?* と *Whom did Mary talk to?* の意味表示が一致する。前置・残置は `PrepVerb` の選ぶ前置詞を共有し、疑問文・間接疑問文・引用は `WhBody` を共有する。
- **検査と表示**　名詞の可算性、目的語の重複、*whom* の空所、前置詞を前に出した文の主語について型検査の失敗例を4件追加し、合計131件。動詞と前置詞の7組で前置・残置と語順を計49件検査した。ビューアでは *on the roof of which house* の内側で *of* の目的語も示す。
- **今後**　*whose* 単独、不可算名詞を伴う形、定形補文を越える前置詞句全体の前置を残す。*call / leave / read* の語形と複数の語義・補語の取り方は第31段階で語彙側にまとめた。

### 31. 動詞の語義と補語の登録（完了）

- **登録箇所**　[Verbs.agda](src/English/Verbs.agda) で見出し語ごとに5語形と SV・SVO・名詞句補語の SVOC の各欄を明示する。語義、意味役割、選択制限、目的句と二次述語の可否を用法ごとに記録し、許可された候補を `index-uses` で集約した。*call* は電話と命名、*leave* と *read* は自他の両方を扱う。
- **目的の不定詞**　*arrive / come / go* も同じ登録表に移し、主節が SV か SVO かに応じて目的句を付ける。*I called (him) to tell him …* の区別を保ち、*Tom left his office to see Mary.* や *Mary reads it to learn.* でも目的句の動作主が主節の主語と一致する。
- **構文と意味**　*Mary reads a book to learn.* で不定詞が読む目的を表す木と、本を修飾する木を残した。後者では本が学ぶため `Literal` を満たさない。ビューアで両者の不定詞の主語を比較できる。
- **検査**　6語の10用法に5語形を適用し、目的句を付けた45件と合わせて95件を検査した。対象外の用法と未判断の用法をそれぞれ組み立てる型検査の失敗例を追加し、合計133件。
- **今後**　同じ文型に複数の語義を登録する場合、主節の目的語が空所になる場合の目的句、補文を選ぶ語の移行を残す。第32段階で不変化詞との組み合わせも見出し語ごとに登録した。

### 32. 句動詞と前置詞を取る動詞（完了）

- **語順**　[動詞の登録](src/English/Verbs.agda)から *pick up / turn on / turn off* を集約した。*pick up the book* と *pick the book up* は語順だけが違い、意味表示は一致する。人称代名詞は *pick it up*、前置詞の目的語は *look at it* の順で、逆にした場合は異なる診断を返す。
- **空所と受動態**　*Which book did Mary pick up?* は直接目的語の空所を一つ持つ。*Which book did Mary look at?* は前置詞の目的語を問うので *At which book …?* も許す。同じ対比を関係節で検査し、*look at / talk to* では前置詞の目的語が主語になる受動態も扱った。
- **検査**　ビューアでは3用法と5語形の組み合わせごとに、名詞句の2語順と人称代名詞の正誤を検査した。誤った代名詞の位置、空所の種類、未登録の組み合わせ、未判断の受動化について型検査の失敗例を4件追加し、合計137件。
- **今後**　単独の *pick / turn*、不変化詞と前置詞の両方を取る用法、ほかの前置詞の目的語の受動化を残す。第33段階では準動詞の否定と修飾位置を扱った。

### 33. 準動詞の否定と修飾位置（完了）

- **否定の範囲**　*John tried not to leave.* は下位の出来事に否定を付ける。*John did not try to leave.* は主節に否定を持つ。両者の意味表示が異なること、*not to* と *to not* がこの断片で同じ否定を表すことを証明した。語順は `ToForm` に残す。*The goal is not to leave.* はビューアで主節と不定詞節の否定を切り替えて読める。
- **主語と空所**　*John told Mary not to examine herself.* は目的語コントロール、*It is difficult for Mary not to examine herself.* は明示された主語を持つ。動名詞も `IngForm` で否定を記録し、主語を引き継ぐ場合と所有格・目的格を伴う場合を区別した。否定を加えても空所を引き継ぐ規則と `Literal` の条件を保つ。
- **目的句の位置**　*To see Mary, John came home.* と *John came home to see Mary.* で構文木を共有し、`ClauseForm` で位置を選ぶ。文頭の目的句は空所を残せず、主節に目的語があっても主語が目的句の動作主になる。
- **検査**　ビューアで不定詞の8語形に否定の2語順を適用した。天候の虚辞を要求する補文と Control の不一致、動名詞と文頭の目的句の未充足の空所を型検査の失敗例に追加し、合計140件。
- **今後**　否定の目的句は第34段階で扱った。原形不定詞の否定、不定詞の理由・結果用法を残す。

## 第四期の開発順序

[対応表の未対応項目](coverage.md#未対応の境界)から、既存の構文と比べて語順や主語の違いを確かめられる例を選ぶ。第38段階以降は候補とする。

| 段階 | 取り組む項目 | まず比べる例 | 検査の要点 |
|---|---|---|---|
| 34（完了） | [目的の不定詞と副詞節](README.md#目的の不定詞と副詞節) | *John left in order to see Mary.* / *John left so that Mary could see him.* | 誰が見るのか、否定の位置、前置と後置 |
| 35（完了） | [命令文と否定命令](README.md#命令文と否定命令) | *Leave.* / *Don't leave.* / *Mary told John, "Don't leave."* / *Mary told John not to leave.* | 聞き手と省略された主語、原形、否定の *do*、引用と間接話法の対応 |
| 36（完了） | [個数と量の疑問句](README.md#個数と量の疑問句) | *How many books did Mary read?* / *How much water did Mary drink?* | 可算性と数、主語と目的語、直接疑問と間接疑問の語順 |
| 37（完了） | [名詞句の等位接続](README.md#名詞句の等位接続) | *John and Mary are here.* / *Mary saw John and Tom.* | 主語の数と人称、目的格、節の等位接続との区別 |
| 38 | 補文を選ぶ動詞の登録 | *John tried to leave.* / *John tried leaving.* | 第31段階の語彙登録を補文に広げ、語形を共有する語義と補文の種類を結び付ける |

### 34. 目的の不定詞と副詞節（完了）

- **目的の不定詞**　*in order to / so as to* に加えて *in order not to / so as not to* を文頭と文末に置ける。*In order to examine herself, Mary called John.* の意味上の主語は Mary。主節が目的語を取っても主語の対応は変わらない。
- **定形の目的節**　*so that / in order that* を従属接続詞に追加した。節ごとに主語と時制・法助動詞・否定を指定できる。*John left so that Mary couldn't see him.* では Mary が見る側で、否定も目的節にある。代名詞の指示先は確定しない。
- **検査**　前置・後置の往復、否定の範囲、主語と再帰形、字義どおりの解釈を検査した。ビューアでは不定詞8形を11か所で検査した。*in order to* と定形の目的節からの目的語の取り出し、目的の不定詞と天候の主語要求の不一致を失敗例に加え、合計143件。
- **今後**　*so that* の結果の読み、*that* を省いた *so*、目的の不定詞でのほかの否定位置、目的句を付けられる動詞の拡充を残す。

### 35. 命令文と否定命令（完了）

- **原形と否定**　*Leave.* と *Don't leave.* を同じ命令文の肯定・否定として扱う。*Please be careful.* や *Don't be late!* の *be* は原形。*late* は既存の形容詞の登録に加えた。
- **省略された主語**　*Leave.* は聞き手が単数でも複数でも成立する。*Examine yourself.* と *Examine yourselves.* では再帰代名詞が数を指定する。引用の中では、伝達節で指定した聞き手と数が合う形を採用した。
- **話法**　*Mary told John, "Don't examine yourself."* と *Mary told John not to examine himself.* はどちらも John が自分を診察することを否定する。引用では二人称、間接話法では目的語コントロールに従って三人称になる。
- **検査**　ビューアで五文型と受動態を、*please* の有無、肯定・否定と短縮、文末記号の組み合わせで96通り検査した。命令に残る目的語の空所、天候の主語要求、引用での聞き手の数の不一致を型検査の失敗例に加え、合計146件。
- **今後**　主語を明示した命令、強調の *do*、*let's*、文末の *please*、呼びかけを残す。

### 36. 個数と量の疑問句（完了）

- **可算性と数**　`WhNominal` に `amount-wh` を加えた。名詞の可算性から *how many* と複数形、*how much* と単数形の組み合わせが決まる。比較表現と名詞の語形変化を共有する。
- **主語と目的語**　*How many boys examine themselves?* は疑問句が主語。*How many books does Mary read?* は Mary が主語で、疑問句は *read* の目的語。間接疑問では *I know how many books Mary read.* の語順になる。前置詞の前置・残置、引用も既存の疑問文の仕組みで扱う。
- **語彙と意味**　*drink* の自動詞・他動詞の用法と活用を同じ見出し語に登録した。*How much water did Mary drink?* と *How many books did Mary drink?* は両方とも木を作れ、飲めるものを要求する字義どおりの読みは前者に成立する。
- **検査**　可算性の不一致2件、主語の問いに残った空所、目的語の問いで埋まっている空所を型検査の失敗例に加え、合計150件。ビューアでは各疑問句の内部と空所を表示する。JavaScript 版では登録済みの名詞45件を主語と目的語に置き、直接・間接疑問の往復と数や語順などを変えた反例を計360通り検査した。
- **今後**　名詞の省略、*how many of them* などの部分を表す句、値段の *How much* を残す。

### 37. 名詞句の等位接続（完了）

- **格と一致**　`and-np` で二つの `NP referential` を結ぶ。同じ木から主格の *John and I* と目的格の *John and me* を生成する。全体の数は複数。人称は一人称、二人称、三人称の順で優先し、再帰代名詞にも反映した。
- **節との区別**　*Mary saw John and Tom read this book.* は、*John and Tom* が一つの目的語で *read* が原形の木と、*Tom* が第2節の主語で *read* が過去形の木を返す。ビューアでは接続の単位を候補ごとに表示する。
- **意味**　`groupE` に両者の指示対象を残す。*John and this book sleep.* は木を作れるが、本が *sleep* の主語の選択制限を満たさない。量化子を含む名詞句の接続については作用域の計算を保留した。
- **検査**　主語と目的語の格、疑問文、主語共有、再帰形、目的語コントロールを検査した。天候の *it*、存在文の *there*、出来事を表す主語をこの構文で結ぶ項を型検査の失敗例に加え、合計153件。ビューアでは名詞句34種類を8か所で検査する。
- **今後**　*or / nor*、コンマによる列挙、一組としての単数一致、集合的な読みと分配的な読みの区別を残す。

## 規模が大きくなったときの判断

### 語彙を増やす単位

まず既存の語と少数の対照語で各規則を検査する。同じつづりに複数の語義や補語の取り方を許し、
語彙素 `read`、語形 `reads`、読む対象を表す名詞句、その指示対象を別々に扱う。
同じクラスの語を追加する作業が定型化したら、見出し語・不規則活用・語義・フレームを表にして Agda の語彙定義を生成する。
生成した定義にも `--safe` の検査を行う。

### 語彙を本格的に増やす前に登録方法を見直す

構文の区別が固まるまでは現行の語彙クラスを使う。語彙の拡充に入る前に、一つの語義を登録する時点で、その品詞について検討すべき特性を一覧できる構成に移行する。各用法を別々の場所で思い出して追記する必要があると、語の持つ性質を見落としやすい。

- 第27段階で一般形容詞の `AsState` と `state-predicates` を同じ登録情報から導出した。第31段階では動詞6語で、同じ登録情報から複数の結合価の候補を導出した。
- `leave` の自動詞・他動詞に続き、`try` の補文のように同じ見出し語が異なる種類の補文を取る場合にも広げる。構文上の許可と `Literal` の条件は分けて保つ。
- 品詞ごとに特性をまとめたレコードを用意し、各語義の登録箇所で全フィールドを明示する。例えば用法の可否は「該当する」「該当しない」「未判断」を区別し、省略時に一律で不可とする既定値は設けない。新しい特性を追加した際にも、既存の語義ごとに判断する箇所が分かるようにする。
- 初期化時に全語彙を走査し、明示された特性をもとに各語義を該当する全ての用途に集約する。生成と解析はその結果を共有する。

### 型を広げるきっかけ

- **補語と空所**　動詞が通常要求する複数の補語と、離れた位置で解釈される空所を分ける。二重目的語を扱う時点では、空所は現在の一つまでとし、複数必要な対比例が出た段階で一般化する。
- **節**　主節か埋め込み節か、何を問うかによって定形の位置を検査する。疑問の意味と倒置の有無を区別する。
- **主語**　Raising は下位の主語要求を共有し、Control は制御項に独自の意味役割を与える。天候・指示・外置の *it* は `SubjectKind` で区別する。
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
