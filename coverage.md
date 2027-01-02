# 英語文法の対応表

五文型の表は現在表現できる構造と未対応の範囲を示します。続く分野ごとの表には [test/Positive.agda](test/Positive.agda) のテスト名または確認した結果を記します。
[開発計画](plan.md#第四期の開発順序) には、ここから広げる範囲と例文があります。

- **生成・解析**　「往復」は `RoundTrip` による綴りの照合と、解析候補が元の木と形式の1件になることの検査です。曖昧な例は候補を列挙します。
- **不適格例**　入力の候補が0件になる例を載せます。[型検査で失敗する項](test/negative/)は別に検査します。未登録の語は `unknown-word`、既知語の失敗は `rejected` です。[失敗位置と期待した形](README.md#解析が止まった位置を読む)は `agreement-detail`、`relative-detail`、`embedded-order-detail` などで検査します。
- **意味**　主に項の対応、節の指定、選択制限を検査します。真偽を計算する範囲は [量化と作用域](README.md#量化と作用域) に限ります。

## 五文型の各位置

「可」は該当する構造があり、選択する述語が少なくとも一つあることを示します。「未」は未対応、「別」は別の構文として扱うものです。
「—」はこの表で想定する役割に該当しません。いずれも英語一般の可否を判定する記号ではありません。

| 文型と位置 | 固有名・人称代名詞・指示代名詞 | 普通名詞句・修飾を含む名詞句 | 形容詞句 | 前置詞句 | 平叙節・疑問節 | to 不定詞 | 動名詞 | 原形・分詞 |
|---|---|---|---|---|---|---|---|---|
| S | 可・主格 | 可・数の一致 | — | — | 別・平叙節の外置 | 可・SVC の主語、外置も可 | 可・節全体で単数 | — |
| SVC の C | 可・同定 | 可・分類 | 可・比較や Tough も | 未 | 未 | 可・目標の内容など | 可・趣味の内容など | 別・進行と受動 |
| SVO の O | 可・目的格 | 可 | — | 別・前置詞の目的語 | 可・述語が選択 | 可・want / try | 可・enjoy など | — |
| SVOO の O₁ | 可・目的格 | 可・受け手 | — | 別・to 与格 | — | — | — | — |
| SVOO の O₂ | 可・目的格 | 可・対象 | — | — | 可・*tell* の平叙節 | 未 | 未 | — |
| SVOC の O | 可・目的格 | 可 | — | — | 別・平叙節の外置 | 別・外置と Raising / Control | 未 | — |
| SVOC の C | 可・命名など | 可・身分など | 可・状態や判断 | 別・*see O as C* | 未 | 可・ECM | — | 可・知覚と使役 |

- **V の選択**　SV の *sleep*、SVC の *be / become / look*、SVO の *persuade*、SVOO の *give*、SVOC の *make* などを登録しています。
  *give Mary a book* と *make Mary a teacher* は語順が同じでも、動詞が選ぶ枠によって O₂ と C に分かれます。*look happy* は SVC、*look at John* は SV ＋ 前置詞句です。
- **形容詞の位置**　`make test-viewer` は一般形容詞全語を *be / become / look* の補語・名詞修飾・自動詞と他動詞の後の二次述語・年齢と長さの数量表現（絶対量と差）の計10か所で検査します。同じ綴りの副詞で成立する場合は構文木の種類を区別します。
- **数量句の位置**　[副詞的目的格と数量句](README.md#副詞的目的格と数量句)では *walk three miles* は SV、*cost ten dollars* は SVO（`measure-O`）、*be ten meters wide* は SVC です。ビューアで数詞10語と単位6語の全組み合わせについて、単数と複数のどちらを受け付けるか検査します。
- **位置を変えた検査**　`make test-viewer` は分詞の前置・後置修飾、程度表現、自由関係節を含む[名詞句34種類](viewer/test.mjs)を SV・SVC の S、SVO の O、SVOO の O₁・O₂、SVOC の O、SVC・SVOC の C に入れます。
  計272件で文型、元の名詞句の復元、再生成した綴りを照合します。意味的に奇妙な組み合わせも含む統語の検査です。
- **分類の限界**　[文型の表示](src/English/Patterns.agda)では平叙・疑問・動名詞の補文と *want / try* の不定詞補文を O として表示し、*give a book to Mary* は SVO に受け手の句が続くと分析します。
  目的語繰り上げの ECM は SVOC とします。*talk to* などの `PrepVerb` は前置詞句を前に出した場合も SV とします。主語繰り上げ、目的語 Control、受動などは個別の構造を表示します。*it* と *there* の非指示用法は主語要求が合う位置に限られます。
  名詞を修飾する不定詞、目的を示す不定詞は下の[補文と依存関係](#補文と依存関係)を参照してください。

## 基本文と動詞句

| 項目 | 構文木 | 生成 | 解析 | 不適格例 | 意味 |
|---|---|---|---|---|---|
| SV・SVO | `unary` / `transitive` | `sleeping-book-text` / `reading-text` | `sleeping-book-round-trip` / `book-round-trip` | `missing-object` | `reading-roles` / `no-literal-sleeping-book` |
| [連結動詞](README.md#連結動詞と主格補語) | `link-nominal` / `link-adjective` | `became-teacher` / `became-happy` / `looks-happy` | 往復。疑問・否定は `did-become` / `does-look` / `does-not-look` | `missing-become-complement` / `no-direct-look-nominal` / `no-finite-look-after-do` | `teacher-change` / `happy-change` / `happy-appearance` / `no-book-teacher` |
| *look at* | `with-prep` / `prep-gap` | `looks-at-john` / `who-look-at` | 往復。進行形は `who-looking-at` | `look-without-at` / `look-without-target` | `look-target` |
| [分離できる句動詞](README.md#句動詞と前置詞を取る動詞) | `phrasal` / `particle-first` / `transitive` | `particle-before` / `particle-after` / `particle-personal` / `particle-possessive` | 往復。再帰形と受動態は `particle-reflexive` / `particle-passive` | `reject-after-up` / `reject-after-up-her` / `reject-missing-object` | `particle-order-roles` / `passive-roles` / `no-book-agent` |
| 不変化詞と前置詞の空所 | `object-gap` / `prep-gap` / `pp-site` | `particle-question` / `stranded-at` / `fronted-at` | 往復。関係節は `particle-relative` / `stranded-relative` / `at-relative` | `reject-fronted-particle` / `reject-before-at` | `fill-particle` / `same-prep-question` |
| 前置詞の目的語の受動化 | `passive-prep` | `at-passive` / `to-passive` | 往復。動作主の明示と省略 | [未判断の組み合わせ](test/negative/UnassessedPrepPassive.agda) | `prep-promotion` |
| [動詞の語義と補語](README.md#動詞の語義と補語を登録する) | `verb-entry` / `VerbUse` / `index-uses` | `called-alone` / `called-someone` / `called-name` | 9語の15用法。活用の共有は `same-paradigm` | `no-arrival-object` / `no-read-name` | `call-senses` / `call-arguments` / `no-phone-water` |
| 自動詞 *read* | `readActivityV` | `enjoy-reading-activity` / `make-read` / `while-reading-activity` | 往復。外置は `tough-it` | `no-examining` / `no-make-examine-gap` | `activity-it-roles` |
| [名詞句の等位接続](README.md#名詞句の等位接続) | `and-np` / `groupE` | `joined-subject` / `joined-object` / `joined-prep-case` | `joined-question` / `joined-shared-subject` / `independent-after-object` | `no-left-objective` / `no-right-subjective` / [形式主語](test/negative/ConjunctWeather.agda) | `joined-object-roles` / `joined-possession` / `no-literal-joined-book` |
| 等位名詞句の人称・数 | `joined-concord` | `joined-first` / `joined-second` / `joined-third` | `joined-ourselves` / `joined-yourselves` / `joined-themselves` / `joined-control` | `no-singular-joined` / `no-wrong-group-person` | `joined-pronoun-roles` / `joined-binding` |
| 人称・数・格 | `pro` | `she-text` | `she-round-trip` / `ambiguous-you` | `subject-case-mismatch` / `plural-mismatch` | `pronoun-roles` |
| [程度表現と冠詞](README.md#程度表現と冠詞の位置) | `suchD` / `article-noun` | `such-an` / `so-old-a` / `so-good-an` / `too-difficult-a` | `such-plural` / `such-news` / `as-good-a` | `no-bare-such` / `no-such-news-article` / `no-so-before-article` / `no-wrong-so-article` | `as-good-standard` |
| 定冠詞の前の数量表現 | `allThe` / `bothThe` / `halfThe` | `all-books` / `both-books` / `both-participle` | `half-book` / `half-books` | `no-both-singular` / `no-all-singular-verb` | 数量の計算は対象外 |
| *no* と比較 | `noD` / `noSuchD` / `no-greater` / `noLessArt` | `no-books` / `no-such-book` | `no-taller` / `no-less` | `no-such-indefinite` / `no-less-as` | `no-less-standard` |
| 譲歩の句 | `howeverArt` | `front-degree-form` | `parse-front-degree` で `however-problem` | `no-however-exclamation` | 節内の対応は `however-roles` |
| [命令文と否定命令](README.md#命令文と否定命令) | `imperative` / `command` / `issue` | `order-leave` / `order-stay` / `order-copula` | 再帰形は `order-one` / `order-many` | `no-past-command` / [空所](test/negative/ImperativeGap.agda) / [天候](test/negative/ImperativeWeather.agda) | `order-stay-content` / `order-many-content` / `no-book-command` |
| [感嘆文](README.md#感嘆文と程度を尋ねる疑問文)の補語 | `exclamation` / `DegreeBody` | `book-bang` / `book-period` / `this-exclamation` / `good-exclamation` | 往復。句は `what-book` / `how-problem` | `no-what-singular` / `no-how-agreement` / `no-front-object` | `book-complement` / `same-exclamation` |
| 感嘆文の目的語・副詞 | `fronted-object` / `fronted-manner` | `object-exclamation` / `careful-exclamation` | 往復。短縮形は `careful-progressive` | `no-what-resumption` / `no-how-object-gap` | `object-exclamation-roles` / `manner-exclamation` / `no-literal-careful-reader` |
| 句だけの感嘆 | `FrontDegree` / `short-exclamation` | `short-flowers` / `short-news` / `short-beautiful` / `short-old` | 往復。句は `parse-front-degree` | `no-what-plural-article` / `no-what-mass-article` / `no-fragment-period` | `no-flower-tense` |
| 程度を尋ねる疑問文 | `how-question` / `how-clause` | `problem-question` / `problem-exclamation` / `careful-inquiry` | 往復。埋め込みは `embedded-how-text` / `embedded-careful` | `no-how-direct-order` / `no-how-embedded-order` | `problem-inquiry` / `embedded-how-roles` |
| 限定詞・可算性 | `common` | `indefinite-apple` | 往復 | `wrong-article` / `no-indefinite-water` | 代表個体。*every* と *a/an* は後述 |
| 形容詞の SVC・SVOC | `copular` / `object-predicate` | `singular-book` / `make-text` | 往復 | `no-object-complement` | `happy-mary` / `make-roles` |
| [一般形容詞の語彙](README.md#一般形容詞を追加する) | `adjective-entry` / `state-predicates` / `scales` | `hungry-state` / `hungry-modifier` / `hungry-comparison` / `hungry-superlative` | 往復。補語と様態副詞は `careful-property` / `careful-arrival` | `no-careful-as-state` と `no-unassessed-state` で対象外と未判断の診断を区別 | `hungry-roles` / `hungry-literal` / `hungry-book` / `no-hungry-book` |
| [主語を説明する二次述語](README.md#主語を説明する二次述語) | `depictive` / `homeward` / `possessed` | `home-as-singer-text` / `left-tired-text` | 往復。空所は `office-question-text`、複数は `plural-singers` | `no-weather-depictive` / `no-singular-role` | `home-as-singer-roles` / `left-tired-roles` / `no-literal-depictive` |
| 指示代名詞・名詞句の SVC | `pro` / `copular-np` | `this-text` / `these-text` / `relative-complement-text` | 往復。疑問・否定も検査 | `this-agreement` / `no-bare-book` | `this-meaning` / `this-scope` / `no-literal-book` |
| SVOO と名詞句の SVOC | `double-object` / `object-nominal` | `two-objects-text` / `teacher-text` / `naming-text` | 往復。文型は `svoo-pattern` / `svoc-pattern` | `naming-case` / `keep-frame` | `teacher-roles` / `naming-roles` |
| *persuade* の目的語 | `transitive` / `control-o` / `object-gap` | `persuade-object` / `persuade-control` / `persuade-tough` | 往復 | `no-doubled-patient` | `persuade-roles` / `no-book-patient` |
| SVOO・与格交替 | `double-object` / `to-dative` | `show-text` / `show-to-text` | 往復 | `no-double-explain` | `same-dative-roles` |
| 疑問・否定・相・態 | `ClauseForm` / `passive-by` | `reading-negative` / `passive-question` | 往復 | `no-finite-after-do` / `no-past-after-passive` | `negative-content` / `passive-roles` |
| [法助動詞](README.md#法助動詞と準助動詞) | `with-modal` / `chain` / `HasForm` | `must-perfect` / `should-progressive` / `ought-passive` | 往復。倒置は `should-question` / `shall-question` / `ought-inversion`、短縮は `ought-negative` / `should-negative` | `no-double-modal` / `no-modal-do` / `no-ought-bare` / `no-participle-after-have` | `should-perfect-uses` / `must-perfect-uses` / `could-uses` / `same-modal-uses` |
| [準助動詞と一般動詞](README.md#法助動詞と準助動詞) | `haveToV` / `needToV` / `ableA` / `dareV` / `bare-dare` | `obligation-past` / `need-there` / `able-future` / `dare-bare` | 往復。`have-to-question` / `need-inversion` / `need-lexical` / `dare-inversion` / `dare-lexical` | `no-plain-need` / `no-need-inverted-to` / `no-lexical-need-bare` / `no-able-weather` | `obligation-roles` / `odd-obligation-impossible` / `dare-roles` |
| [法助動詞と否定の作用域](README.md#否定と法助動詞) | `ModalReading` / `modalized` / `neg` | `prohibition` / `no-obligation` / `no-obligation-have` | 往復 | — | `must-not-scope` / `need-not-scope` / `unnecessary` / `may-not-orders` / `could-times` / `might-time` |
| [主語と助動詞の短縮](README.md#短縮形を展開する) | `written` / `attach-aux` | `short-will` / `short-have` / `short-has` | `ShortPair` で両表記を往復。曖昧性は `two-expansions`、所有格は `curly-owner` | `no-short-agreement` / `short-modal-detail` / `short-perfect-detail` | `left-meanings` / `same-contraction-content` / `short-odd-literal` |
| 否定の短縮と倒置 | `contract-not` / `inverted-negative` | `short-negative` / `short-cannot` | `inverted-do` / `inverted-cannot` / `wh-negative-contraction` / `first-person-inversion` | `no-first-person-arent` / `no-double-not` | `same-contraction-scope` |
| [否定語の前置と倒置](README.md#倒置強調分裂文) | `frequent` / `frequency-form` | `never-middle` / `never-front` / `inverted-do-support` | 往復。`inverted-be` / `inverted-passive` / `need-never` / `never-need` | `missing-auxiliary` / `no-inverted-agreement` / `no-inverted-finite` | `frequency-order` / `inverted-not-request` |
| [強調の *do*](README.md#倒置強調分裂文) | `emphatic` | `emphatic-present` / `emphatic-past` | 往復。`emphatic-have` | `emphatic-bare` / `no-emphatic-modal` / `no-emphatic-copula` | `emphatic-content` / `emphatic-scope` |
| [分裂文](README.md#倒置強調分裂文) | `cleft` / `FocusCase` / `CleftMarker` | `cleft-subject-text` / `cleft-object-text` / `cleft-preposition` | 往復。`cleft-distance` / `cleft-object-zero` / `cleft-or-relative` / `cleft-plural` | `no-cleft-omission` / `no-cleft-resumption` / `no-cleft-agreement` | `cleft-subject-role` / `cleft-object-role` / `odd-cleft-impossible` |
| [知覚動詞](README.md#知覚と使役の目的格補語) | `event-object` / `passive-event` | `see-whole` / `see-ongoing` / `seen-whole` / `seen-ongoing` | 往復。名詞修飾との曖昧性は `two-perceptions` | `no-see-to` / `no-seen-bare` / `no-perceiver-binding` | `whole-roles` / `ongoing-roles` / `event-voice` / `no-literal-perceiver` |
| 使役動詞 | `event-object` / `result-object` | `make-understand` / `make-see-it` / `made-to-see` / `let-leave` / `have-fixed-text` | 往復。疑問文は `make-read-gap` / `made-to-read-gap` | `no-make-to` / `no-made-bare` / `no-make-ing` | `make-see-roles` / `have-fixed-roles` / `no-book-initiator` / `no-book-initiator-active` |
| [判断の形容詞補語](README.md#判断を表す-find-と-see-as) | `object-predicate` / `object-tough` | `find-easy` / `see-as-easy` / `find-to-read` | 往復。独自の不定詞主語は `find-for-text` | `no-see-easy` / `no-find-as` / `no-find-filled` | `judgment-roles` / `find-for-roles` |
| [ECM と定形補文](README.md#ecm-と定形補文) | `raise-o-with` / `passive-ecm` / `declarative-clause` | `ecm-teacher` / `believed-perfect` / `believe-that` / `believe-zero` | 往復。形式主語は `expected-rain` / `believed-there`、空所は `passive-ecm-gap` | `no-ecm-he` / `no-finite-him` / `no-ecm-agreement` | `ecm-voice` / `ecm-by-roles` / `believe-content` |
| Raising・Control | `raise-s` / `control-o` など | `raised-weather-text` / `object-controller-text` | 往復 | `no-weather-control` | `raising-voice` / `control-voice-differs` |
| [形式主語](README.md#形式主語と形式目的語) | `extrapose-s` / `delayed-to` / `delayed-that` | `delayed-reading` / `formal-and-weather` / `clear-explicit` / `clear-implicit` | 往復。指示代名詞と形式主語の両方は `tough-it`、疑問文は `formal-wh` | `no-difficult-that` / `no-delayed-resumption` | `to-extraposition` / `tough-extraposition` / `odd-delayed-impossible` |
| [形式目的語](README.md#形式主語と形式目的語) | `extrapose-o` / `findIt` / `makeIt` | `find-delayed` / `find-delayed-for` / `made-clear` | 往復。曖昧性は `two-readings-of-it`、空所は `find-delayed-wh` | `no-formal-him` / `no-delayed-misbinding` | `find-delayed-roles` / `leaving-roles` / `leaving-place-roles` |
| [形容詞と *enough*](README.md#程度表現と冠詞の位置) | `degree-to` / `degree-adjective` | `too-young-text` / `old-enough-text` / `enough-for-text` | `enough-preposition` / `enough-raising` / `enough-passive` / `enough-perfect` | `no-enough-before-adj` / `no-for-nominative-enough` / `no-filled-enough` | `old-enough-roles` / `enough-for-roles` / `odd-enough-impossible` |
| 数量の *enough* | `enoughPlural` / `enoughMass` | `enough-books` / `enough-mass` | 往復 | `no-enough-count` | `enough-books-reader` |
| Tough・Degree | `be-tough` / `be-degree` | `combined-text` / `degree-object` | 往復。修飾位置による複数候補も検査 | `no-tough-passive` | `tough-preserved` / `degree-preserved` |

## 補文と依存関係

| 項目 | 構文木 | 生成 | 解析 | 不適格例 | 意味 |
|---|---|---|---|---|---|
| [同格と同一指示](README.md#同格と名詞の内容節) | `apposed` / `by-relation` / `by-class` | `friend-lives` / `brother-lives` / `singer-aside` | `friend-phrase` / `added-name-lives` / `brother-polar` / `final-apposition` / `medial-apposition` | `missing-apposition-comma` / `no-apposition-plural` | `friend-referent` / `brother-roles` / `no-aside-book` |
| 名詞の内容節と関係節 | `with-content` / `noun-clause` / `relativized` | `news-relative` / `news-complete` / `fact-weather` | `news-readings` / `news-phrase` で2件 | `no-content-book` / `no-which-content` | `news-content` / `news-relative-roles` / `no-literal-news-location` / `no-sleeping-news-subject` |
| 名詞の後での接続詞・関係詞の省略 | `licenses-content` / `zeroC` / `contact` | `fact-marked` / `fact-unmarked` | 往復。関係詞の省略は `news-contact` | `no-bare-news-content` | `same-fact` |
| [直接話法](README.md#直接話法と間接話法) | `direct-speech` / `quote-form` | `said-happy-text` / `said-location` | 引用符と短縮は `said-happy-short`、*you* の数は `addressed-text` | `no-mixed-quotes` / `no-quoted-question-period` / `missing-quote-mark` | `said-speaker` / `addressed-roles` / `quoted-sighting-roles` / `no-literal-speaker` |
| 時制と指示 | `sources` / `reported-place` / `reported-time` | `said-that` / `said-zero` / `said-still` | *then* の修飾先は `said-there` の2件 | 時制の維持は一律に排除しない | `said-reference` / `same-site-later` / `possible-backshift` / `retaining-present` / `possible-would` |
| [否定命令の引用と伝達](README.md#命令文と否定命令) | `quote-directive` / `quote-agreement` / `control-o-to` | `quoted-prohibition-text` / `reported-prohibition` / `request-negative` | `quoted-reflexive` / `quoted-plural` / `reported-reflexive` / `reported-request-negative` | `no-plural-command-to-john` / [数の不一致](test/negative/ImperativeNumber.agda) | `quoted-prohibition-content` / `reported-prohibition-content` |
| 質問と命令・依頼の伝達 | `quote-polar` / `quote-wh` / `quote-command` | `asked-direct` / `asked-wh` / `told-direct-text` / `asked-please` | 間接話法は `asked-indirect` / `asked-if` / `asked-wh-indirect` / `told-indirect` / `requested` | `no-whether-inversion` / `no-indirect-wh-inversion` / `no-tell-question` | `asked-quoted-content` / `asked-content` / `earlier-question` / `told-direct-actor` / `told-indirect-actor` |
| [電話と目的の不定詞](README.md#電話の相手と伝える相手) | `purpose-of` / `phone-head` / `tell-that` | `called-to-tell` / `called-him-to-tell` / `called-mary-to-tell` | 短縮・展開の往復。命名との曖昧さは `call-water` | `no-subject-case-target` | `phone-implicit` / `phone-explicit` / `different-listeners` / `go-actor` / `no-phone-water` |
| 平叙の *that* 節 | `that-clause` | `thought-question` | 往復 | `embedded-inversion` | `thought-content` |
| [不定詞の否定](README.md#準動詞の否定と目的句の位置) | `to-form` / `control-s-to` / `raise-s-to` | `lower-negative-text` / `upper-negative-text` / `split-negative-text` | 完了は `negative-perfect-text`、空所は `negative-gap` | `missing-negative-to` / `no-finite-negative` | `different-negations` / `same-negative-meaning` / `negative-odd-impossible` |
| 否定不定詞の主語 | `control-o-to` / `delayed-infinitive` | `negative-object-control` / `negative-for-text` | 往復。繰り上げは `negative-weather` | `no-wrong-controller` / [天候の主語要求](test/negative/NegatedControlWeather.agda) | `negative-object-roles` / `negative-for-roles` |
| 動名詞の否定 | `ing-infl` / `controlled-ing` / `independent-ing` | `negative-ing-text` / `negative-genitive-text` | 往復。主語は `negative-ing-subject` | [名詞的用法の空所](test/negative/NegativeGerundGap.agda) | `negative-genitive-roles` |
| [目的句の前置](README.md#準動詞の否定と目的句の位置) | `initial-purpose` / `purpose-host` / `home-head` | `home-purpose-final` / `home-purpose-first` | 往復。主節が SVO なら `front-phone-text` | `front-no-object-binder` / `front-no-unfilled-gap` / `front-no-unlicensed-host` | `purpose-placement` / `home-purpose-roles` / `front-phone-roles` |
| [目的の不定詞と否定](README.md#目的の不定詞と副詞節) | `purpose-vp` / `extended-purpose` | `order-text` / `order-negative` / `so-as-negative` | 前置は `order-first` / `so-as-first`、受動は `purpose-passive` | `missing-order-to` / `no-order-object-controller` / [空所](test/negative/MarkedPurposeGap.agda) / [天候](test/negative/PurposeWeather.agda) | `order-roles` / `purpose-variants` / `order-phone-roles` / `odd-purpose-fails` |
| [定形の目的節](README.md#目的の不定詞と副詞節) | `linked` / `soThatC` / `inOrderThatC` | `so-that-final` / `so-that-initial` | `order-that-first` / `order-that-negative` | `missing-that-subject` / [目的節の空所](test/negative/PurposeThatGap.agda) | `so-that-roles` |
| 不定詞・動名詞補文 | `control-s-with` / `gerund-clause` | `perfect-infinitive` / `perfect-gerund` | 往復 | `no-enjoy-infinitive` / `no-bare-gerund` | `perfect-infinitive-meaning` / `enjoy-roles` |
| [動名詞の主語・補語](README.md#動名詞と分詞の見分け方) | `ing-subject` / `equate-ing` | `gerund-subject-text` / `gerund-complement-text` | 往復。進行形は `reading-progressive`、名詞修飾は `reading-postmodifier` | `gerund-agreement` | `same-ing-roles` / `hobby-roles` / `no-literal-gerund` |
| 動名詞の意味上の主語 | `explicit-ing` / `overt-gerund` | `named-reader` / `mind-genitive` / `mind-objective` | 往復。曖昧な格は `two-forms-of-her` | `no-nominative-ing` / `no-overt-try` / `no-wrong-ing-reflexive` | `overt-ing-roles` / `mind-roles` |
| 不定詞の主語・補語 | `to-subject` / `copular-to` / `equate-clauses` | `infinitive-subject-text` / `infinitive-complement-text` / `equative-actions` | 往復。完了受動は `perfect-passive-subject` | `infinitive-subject-agreement` / `infinitive-subject-open` | `infinitive-subject-roles` / `infinitive-complement-roles` |
| *for* と意味上の主語 | `for-subject` / `to-clause` | `for-subject-text` / `for-weather` | 往復。再帰形は `for-reflexive` | `no-for-nominative` / `no-for-misbinding` | `for-subject-roles` |
| [Tough・Degree の *for*](README.md#tough-構文で見る人を明示する) | `tough-with` / `degree-with` | `tough-for-text` / `degree-for-text` | 往復。前置詞の空所は `tough-for-prep` | `tough-for-filled` / `tough-for-nominative` / `tough-no-for` | `tough-for-roles` / `tough-for-reading` / `tough-for-inanimate` |
| 不定詞の名詞修飾 | `to-modified` / `head-subject` / `head-object` | `have-book-text` / `have-for-text` / `infinitive-preposition` | 往復。能動と受動も検査 | `no-doubled-infinitive-object` / `no-finite-to-modifier` | `have-book-roles` / `no-reading-book` / `modifier-voice` / `no-literal-reader` |
| [読む目的](README.md#読む目的と本を修飾する不定詞) | `purpose-of` / `sv-head` / `svo-head` | `read-without-object` / `read-with-object` | `purpose-sv-text` / `purpose-svo-text` / `learn-attachments` | `reject-purpose-actor` | `reader-learns` / `book-learns` / `literal-reader-learns` / `no-literal-book-learns` |
| *leave* の自他と付加詞 | `leaveV` / `leavePlaceV` | `leave-without-object` / `left-office-text` | `left-tired-text` / `office-purpose-text` | 目的句の主語は主節と共有 | `left-tired-roles` / `office-purpose-roles` / `purpose-object-subject` |
| 移動の目的 | `purpose` | `purpose-text` / `purpose-question-text` | 往復。再帰形は `purpose-self` | `no-purpose-gap` / `no-purpose-resumptive` | `purpose-roles` / `purpose-question-roles` |
| [疑問副詞](README.md#疑問副詞と数量の疑問文) | `adverbial-question` / `adverb-site` / `be-site` | `where-live` / `where-be` / `when-arrive` / `why-leave` / `how-read` | 往復。短縮は `short-where` / `negative-why` | `missing-where-inversion` / `no-adverb-object-gap` | `place-question-roles` / `place-predicate-roles` |
| 期間と移動距離の問い | `howLongQ` / `howFarQ` | `how-long-sleep` / `how-long-walk` / `how-far-walk` | 往復。天候の主語は `how-long-rain` | `no-sleep-distance` / `no-duration-twice` | `duration-question-roles` / `distance-question-roles` / `no-sleeping-book-question` |
| 疑問副詞と埋め込み | `adverb-clause` / `quote-adverb` | `know-where` / `ask-know-where` / `know-distance` | 引用と間接話法は `quoted-where` / `reported-where` | `extra-where-inversion` / `no-double-adverb-inversion` | `same-adverb-content` |
| 直接 wh 疑問文 | `wh` / `Dependency` | `book-question-text` / `direct-what` | 往復 | `no-missing-inversion` | `question-roles` |
| [個数と量の疑問句](README.md#個数と量の疑問句) | `how-many` / `how-much` / `wh-site` | `ask-book-count` / `ask-water-amount` / `ask-many-subject` / `ask-much-subject` | `know-book-count` / `know-water-amount` / `quote-water-amount` | `no-count-singular` / [可算性](test/negative/HowManyMass.agda) / `no-amount-inverted` | `count-content` / `amount-content` / `no-literal-drink-books` |
| [所有格の疑問句](README.md#所有格と前置詞を伴う疑問句) | `wh-query` / `wh-site` / `whose` | `whose-object` / `whose-modified` / `whose-plural-subject` | `embedded-owner` | `no-owner-mismatch` / `no-owner-resumptive` | `question-owner-roles` / `literal-question-owner` / `no-book-sleeper` |
| 目的格と前置詞の位置 | `whom-site` / `pp-site` | `objective-question` / `ask-fronted` / `ask-stranded` / `ask-stranded-formal` | `ask-fronted-owner` / `ask-stranded-owner` / `negative-pp` | `no-whom-subject` / `formal-prep-object` / `no-prep-twice` / `no-wrong-preposition` | `same-prep-question` / `same-objective-question` / `talk-question-roles` |
| 疑問文の前置詞句と埋め込み | `via-noun` / `wh-complement` / `quote-query` | `ask-fronted-of` / `ask-fronted-which` / `ask-fronted-what` | `embedded-pp` / `quoted-pp` | `no-embedded-pp-inversion` | `question-roof-roles` / `same-wh-content` |
| 制限用法の *that* 関係節 | `relative` | `relative-text` | `relative-parse` / `relative-ambiguity` | `no-relative-escape` | `relative-roles` |
| *who / which* 関係節 | `relativized` / `marked` | `who-relative-text` / `which-relative-text` | 往復。主格・目的格、複数も検査 | `no-personal-which` / `no-book-who` / `no-wrong-relative-agreement` | `who-relative-roles` |
| [非制限用法](README.md#非制限用法と先行詞) | `relative-np` / `nonrestrictive` / `objective-whom` | `restrict-readers` / `supplement-readers` / `supplement-whom` | 文末の補足も `final-supplement` で往復 | `reject-supplement-zero` / `reject-supplement-that` / `reject-missing-relative-comma` / `reject-subject-whom` | `which-students` / `all-the-students` |
| 出来事を受ける *which* | `clause-relative` / `commenting` | `event-which` | 名詞との曖昧さは `book-or-event` | `reject-event-plural` | `departure-roles` / `departure-literal` |
| 所有格の関係詞 | `whose-relative` / `whose-subject` | `possessive-relative` / `relative-possessor` | `relative-possessor-after-prep` / `supplement-owner` | `no-relative-owner-resumptive` | `relative-owner-roles` |
| 関係副詞 | `adverb-relative` | `local-relative` / `temporal-relative` | 往復 | 時の条件は統語から独立に検査 | `odd-time-syntax` / `no-literal-house-time` |
| [主格補語の空所](README.md#補語になる-that-と省略) | `predicative` | `marked-predicate` / `unmarked-predicate` | `object-not-predicate` / `subject-not-predicate` と対比 | `reject-filled-predicate` / `reject-relative-subject-zero` | `former-roles` / `same-former-man` |
| [関係節の修飾先](README.md#前置詞句と関係節のまとまり) | `of-noun` / `of-head` | `single-attachment` | `both-attachments` で4件 | 一致で `sisters-live` / `teacher-lives` の各2件に絞る | `sister-roles` / `resident-teacher-roles` |
| 関係節の前置詞句 | `fronted-pp` / `via-noun` | `moved-in` / `left-in` / `moved-roof` | 往復。元の節は `unmoved-roof` | `reject-pp-zero` / `reject-pp-that` / `reject-doubled-in` / `reject-roof-that` / `reject-wrong-pp` | `same-house` / `same-roof` |
| [自由関係節](README.md#複合関係詞と譲歩節) | `free-relative` / `Dependency` | `first-wins` / `inner-object-outer-subject` / `inner-subject-outer-object` / `free-preposition` | 往復。*you* は `read-whatever` / `read-whichever`、短縮形は `free-short` | `no-free-inner-agreement` / `no-free-outer-agreement` / `no-free-resumption` | `seen-winner-roles` / `selection-roles` / `no-literal-book-sleeper` |
| *whichever* ＋名詞 | `which` / `free-relative` | `free-plural` | `read-whichever` | `no-free-plural-is` / `no-whichever-article` | `selection-roles` |
| [譲歩節](README.md#複合関係詞と譲歩節) | `with-ever` / `nominal-ever` | `whatever-happens` / `no-matter-what` / `regardless-of-choice` | 文頭・文末。後置は `final-whatever` | `no-nominal-no-matter` / `no-ever-main-gap` / `no-ever-comma` | `same-concession` / `independent-roles` |
| 時・場所・様態 | `adverbial-ever` | `whenever-leaving` / `wherever-going` / `however-reading` | 往復。*no matter* との対比は [ビューアの検査](viewer/test.mjs) | `no-adverbial-object-gap` | `ever-ambiguity` / `only-concessive` |
| *however* と程度 | `degree-ever` / `DegreeBody` | `however-problem-text` / `no-matter-how` | 往復。補語は `however-adjective`、副詞は `however-adverb` | `no-degree-resumption` / `no-however-inversion` | `however-roles` |
| 目的格の関係詞の省略 | `contact` | `contact-text` / `contact-preposition` | 往復。時制の曖昧さは `contact-ambiguity` | `no-subject-omission` / `no-contact-resumptive` | `same-relative-body` |
| 接続詞 *that* の省略 | `declarative-clause` / `zeroC` | `known-book-text` / `known-bare-text` / `bare-declarative` | 往復。関係詞も省略する `two-omissions` | `no-inverted-report` / `no-double-report-object` | `same-report` / `same-known-question` |
| 長距離の目的語依存 | `object-site` | `long-question` / `long-control` | 往復 | `no-lower-inversion` | `object-site-meaning` |
| *whether / if* の間接疑問文 | `polar-clause` | `whether-text` / `if-text` | 往復 | `no-inverted-whether` / `no-open-polar` | `same-polar-content` / `whether-roles` |
| *who / what / which* の間接疑問文 | `wh-clause` | `matrix-inversion` / `embedded-prep` | 往復。時制の曖昧さは `indirect-ambiguity` | `no-double-inversion` / `no-second-binding` | `same-wh-content` / `no-indirect-sleeper` |

## 修飾・接続・束縛

| 項目 | 構文木 | 生成 | 解析 | 不適格例 | 意味 |
|---|---|---|---|---|---|
| [頻度と目的語](README.md#副詞的目的格と数量句) | `recurring` / `unitN` | `daily-reading` | `day-readings` で2件、空所は `daily-question` | `no-interval-plural` | `daily-roles` / `daily-activity` / `no-literal-day-object` |
| 期間と距離 | `lasting` / `over-distance` | `slept-hours` / `walk-distance` | `slept-for-hours` / `walk-for-distance` / `daily-duration` / `weather-duration` / `quantity-alone`（句単独） | `no-number-mismatch` / `no-distance-sleep` / `no-duration-object` | `same-duration` / `walk-distance-roles` / `no-book-duration` |
| 価格の数量補語 | `measure-complement` / `costV` | `book-price` / `single-price` | `price-question` | `no-empty-price` / `no-duration-price` | `price-roles` |
| 形容詞の程度と差 | `extent` / `difference` | `river-width` / `measured-age` | `one-year-younger` / `height-difference` | `no-temporal-width` / `no-age-height` | `width-roles` |
| *with* 句の付加先 | `with-instrument` / `with-noun` | `tool-text` / `owner-text` | `pp-ambiguity` で2件 | `bad-prepositional-case` | `distinct-attachments` |
| 分詞の前置修飾 | `pre-modified` | `sleeping-boy` / `broken-chair` / `fallen-tree` | 往復 | `no-pre-object` / `no-pre-agent` | `pre-participle-roles` / `fallen-intransitive` / `broken-passive` |
| 現在分詞の後置修飾 | `post-modified` / `ing-modifier` | `boy-reading-text` / `reading-complement-text` | 往復。進行形と関係節も比較 | `boys-reading-agreement` / `no-participle-escape` | `participle-subject` / `participle-and-infinitive` / `no-literal-participle` |
| 過去分詞の後置修飾 | `post-modified` / `past-modifier` | `written-book-text` / `admitted-boy` | 往復。Tough との組み合わせは `written-book-tough` | `participle-by-case` / `no-active-past-modifier` | `passive-participle-roles` / `written-book-roles` |
| 分詞の完了・受動 | `ing-modifier` / `passive-by` | `being-fixed` / `completed-reading` / `completed-exam-text` | 往復 | [完了の後の語形](test/negative/IngAfterPerfect.agda) | `completed-exam-roles` |
| [分詞構文](README.md#分詞構文と独立分詞構文) | `supplemented` / `shared-part` | `after-reading-text` / `reduced-exam-text` / `after-exam-text` | 文頭・文末を往復。否定は `part-negative-last` | `no-shared-himself` / `no-shared-weather` / `no-part-object` | `same-supplement` / `part-negative-local` / `after-exam-roles` / `no-literal-supplement` |
| 独立分詞構文 | `absolute-part` / `with-participle` | `other-reader-text` / `weather-permitting-text` | 往復。短縮形は `weather-permitting-short`、形式主語は `absolute-it` / `absolute-there` | `no-matrix-binding` / `no-objective-absolute` / `no-finite-absolute` | `other-reader-roles` / `weather-permitting-roles` / `weather-permitting-literal` |
| [形容詞の比較](README.md#副詞と形容詞の比較) | `compare-to` / `compare-clause` / `age-difference` / `graded` | `as-old` / `not-as-old` / `less-careful` / `age-in-years` | 往復。`better-than` / `older-clause` / `twice-as-old` / `increasing-difficulty` | `wrong-equative` / `double-comparative` / `no-age-height` | `comparison-roles` / `no-happy-standard` |
| 最上級と数 | `Rank` / `ranked` / `Domain` | `oldest-boy` / `oldest-of-three` / `best-books` | 往復。`oldest-subject` / `one-of-books` / `one-of-complement` | `no-one-of-singular` / `no-one-of-agreement` / `no-double-superlative` | `oldest-set` |
| 様態副詞・副詞の比較 | `manner` / `degree-manner` | `careful-reading` / `runs-faster` / `fastest` | 往復。`adverb-comparison` / `adverb-question` | `no-split-object` / `no-adverb-double` | `adverb-shared-object` |
| 数量と比較節 | `amount-noun` / `compare-amount` / `Standard` | `more-water-np` / `more-books-text` / `less-water` | 往復。`as-many-books` / `as-much-water` / `fewer-books` | `no-fewer-water` / `no-less-books` / `no-comparison-case` / `no-comparison-agreement` | `more-books-roles` / `no-elided-reader` |
| 相関比較 | `correlative` / `ScaleClause` | `paired-adjectives` / `paired-adverb` | 往復。*read* の時制と自他は `paired-readings` | `no-second-degree` / `no-paired-inversion` | `paired-roles` / `paired-activity-roles` |
| 条件節・従属節 | `linked` / `fronted` | `initial-condition` / `final-condition` | 往復 | `no-conditional-inversion` | `conditional-roles` |
| [仮定法の *were*](README.md#仮定法と条件文) | `were-if` / `were-slot` / `remote-result` | `teacher-were` / `teacher-were-final` / `were-progressive` / `were-passive` | 往復。*you* の単複は `were-you-number` | `no-main-were` / `no-interrogative-were` / `no-were-misbinding` / `no-were-will` | `were-order` / `were-you-roles` / `odd-conditional-impossible` |
| 条件と帰結の時 | `conditional-readings` / `condition-uses` | `past-or-remote` / `past-counterfactual` | 混合仮定法は `present-consequence` / `past-consequence` | `no-final-were-will` | `two-conditional-uses` / `both-earlier` / `mixed-result-use` / `mixed-premise-use` |
| 短縮形 *'d* | `attach-aux` | `short-had` / `short-would` / `short-would-have` | `d-read-both` / `curly-d-read-both` / `short-both-clauses` | `no-d-finite` | `same-conditional-uses` |
| 主語共有・VP 省略 | `share-subject` / `elide-vp` | `shared-text` / `parallel-text` | 往復 | `wrong-auxiliary` | `ellipsis-preserves-meaning` |
| 量化・作用域 | `everyD` / `aD` | `quantified-past` | 往復。木は1件 | `no-every-plural` | `book-readings` で2通り。`Classroom` で真偽を評価 |
| 局所的な再帰形 | `reflexive` | `bound-text` / `object-control-self` | 往復 | `no-matrix-binder` | `bound-once` / `elided-self-roles` |

## 未対応の境界

| 分野 | 今の範囲 | 次に検査する対比 |
|---|---|---|
| [動詞の登録](README.md#動詞の語義と補語を登録する) | *call / leave / read / drink / arrive / come / go* の SV・SVO・名詞句補語の SVOC と *pick / turn* の句動詞を集約 | 同じ文型に複数の語義を登録すること、節・前置詞句を取る用法、ほかの動詞の移行 |
| [形容詞の登録](README.md#一般形容詞を追加する) | 一般形容詞20語で語形・選択制限・二次述語・数量表現を集約 | 補文や空所を要求する形容詞と一般形容詞が語形を共有する場合の整理 |
| [句動詞と前置詞を取る動詞](README.md#句動詞と前置詞を取る動詞) | *pick up / turn on / turn off* の語順と空所。*look at / talk to* の前置詞を残す受動態 | *pick / turn* 単独の用法、*put up with* のように不変化詞と前置詞の両方を伴う用法、前置詞の目的語の受動化を許す範囲 |
| [連結動詞](README.md#連結動詞と主格補語) | *be* に加え、*become* ＋名詞句・形容詞、*look* ＋形容詞、*look at* ＋名詞句 | *look like a teacher*、*look happier*、*feel / sound / get* などの補語選択 |
| [疑問句](README.md#所有格と前置詞を伴う疑問句) | *who / whom / what / which*、*whose* ＋可算名詞、前置詞の前置・残置、[疑問副詞と期間・移動距離](README.md#疑問副詞と数量の疑問文)、[個数と量](README.md#個数と量の疑問句)、程度 | *whose* 単独・*whose* と不可算名詞の組み合わせ、*how many* 単独、*how many of them*、補文を越える前置詞句や副詞の依存 |
| 関係節 | 制限用法と非制限用法、目的語・主格補語の省略、出来事を受ける *which*、主語や目的語に含まれる *whose*、*where / when*、前置詞句の前置と残置、*of* 句の内外への修飾 | *why*、複数の関係節が重なる例、長距離の補語の空所、より深い前置詞句の前置 |
| [複合関係詞と譲歩節](README.md#複合関係詞と譲歩節) | 自由関係節、時・場所・様態・程度、*no matter* との対応 | *whichever* 単独、*whomever*、*whatever* ＋名詞 |
| 平叙補文 | *think / say / know / believe* と *tell ＋ 人* の後で接続詞 *that* を省略可能 | 名詞・動詞ごとの省略の可否と文体差の一般化 |
| [命令文と否定命令](README.md#命令文と否定命令) | 暗黙の二人称と再帰形、文頭の *please*、*do not / don't*、原形の *be* と受動態 | 主語の明示、強調の *do*、*let's*、文末の *please*、呼びかけ |
| [話法](README.md#直接話法と間接話法) | 伝達節を先に置く引用、間接話法の時制・疑問・肯定と否定の命令や依頼 | 引用を先に置く形、引用の入れ子、文脈全体の照応 |
| [不定詞](README.md#不定詞の各用法) | 主語・補語・選択された補文、名詞修飾、*not to / to not*、移動・電話・読書の目的句の前置と後置 | 主節の目的語の空所と目的句の組み合わせ、理由・結果、文脈から決まる主語 |
| [目的の不定詞と副詞節](README.md#目的の不定詞と副詞節) | *in order (not) to / so as (not) to*、*so that / in order that* ＋定形節。文頭と文末 | *so that* の結果用法、*that* の省略、目的の不定詞のほかの否定位置 |
| [分詞の形容詞用法](README.md#分詞による名詞修飾) | 語彙で指定した前置修飾、普通名詞に続く能動・受動・完了の分詞句 | 分詞と他の修飾語の重なり、形容詞化した分詞、非制限用法 |
| [分詞構文](README.md#分詞構文と独立分詞構文) | 主語の共有と独立、完了・受動・否定、文頭と文末 | *with* を伴う形、文中への挿入、接続詞を残す形 |
| 準動詞 | 動名詞の主語・目的語・補語と否定、知覚・使役の原形と分詞、ECM の能動と受動 | 原形不定詞の否定、進行形の動名詞、*make oneself understood*、知覚・使役動詞の語義の拡充 |
| 二次述語 | 移動時の主語を説明する形容詞と名詞句 | 目的語を説明する付加詞、結果を表す構文 |
| [短縮形](README.md#短縮形を展開する) | *'m / 're / 's / 've / 'll / 'd* と否定短縮形。構文木ごとに展開 | 所有の *have* の短縮 |
| [形式主語・形式目的語](README.md#形式主語と形式目的語) | 天候・指示・外置の *it*、不定詞節と定形平叙節の外置 | 疑問節・動名詞節の外置、文脈による読みの選択 |
| [法助動詞と準助動詞](README.md#法助動詞の読みを比べる) | *must / shall / should / ought to / have to / be able to* など、*need / dare* の両用法、完了と否定の読み | 様相を重ねた場合の作用域、話法での義務や推量の読み分け |
| [仮定法と条件文](README.md#仮定法と条件文) | *if* 節の前置と後置、仮定法過去・過去完了、混合仮定法、過去の習慣 | *wish* の補文、*if* を省く倒置、条件節の *will* の用法 |
| [倒置・強調・分裂文](README.md#倒置強調分裂文) | *never / rarely / seldom / hardly ever* の前置、肯定の強調の *do*、名詞句を焦点にする分裂文 | *not only* や場所句による倒置、副詞句の焦点化、疑似分裂文 |
| [程度表現と冠詞](README.md#程度表現と冠詞の位置) | *too / enough* と不定詞、*such a ... / so ... a ...*、*all / both / half the ...*、*no* の働き | 程度や数量の作用域 |
| [比較](README.md#副詞と形容詞の比較) | 形容詞・副詞の原級、比較級、最上級、数量、比較節の省略、反復と相関比較 | 任意の差・倍率や比較範囲、動詞句を明示する比較節、法助動詞・完了形による省略 |
| [感嘆文と程度を尋ねる疑問文](README.md#感嘆文と程度を尋ねる疑問文) | *what / how* の感嘆、句だけの感嘆、直接・間接疑問文 | 倒置を伴う感嘆、埋め込みの感嘆、補語を前置した完了形や法助動詞のある文 |
| [副詞的目的格と数量句](README.md#副詞的目的格と数量句) | *every day* などの頻度、期間、距離、価格、程度と差 | 数字表記、*an hour* などを使う期間、時点を表す *last week*、長さの *how long*、金額の *how much* |
| [名詞句の等位接続](README.md#名詞句の等位接続) | *and* と左右の格、複数の一致と再帰代名詞、節を結ぶ読みとの曖昧性 | *or / nor*、コンマによる列挙、一組の単数、集合的・分配的な読み、量化された名詞句の接続と作用域 |
| [同格と名詞の内容節](README.md#同格と名詞の内容節) | 人名と単数名詞句、文中・文末の補足。*news / fact / idea* の内容節、*fact* の後の接続詞省略 | 複数名詞句・代名詞の同格、補足の入れ子、内容を示す疑問節 |
| 意味解釈 | 単文の一部で量化と否定・様相の作用域を列挙 | 埋め込み節や関係節における量化子の作用域。現在の `scope` は `outside-fragment` を返す |

例文を試す方法は [README](README.md#英文から構文木を探す) を参照してください。
