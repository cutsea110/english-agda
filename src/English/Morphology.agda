{-# OPTIONS --safe #-}
module English.Morphology where

open import Agda.Builtin.String using (String) renaming (primStringAppend to infixr 5 _++_)
open import Agda.Builtin.List using (List; []; _∷_)
open import English.Syntax

place-word : PlaceWord → String
place-word hereAdv = "here"
place-word thereAdv = "there"

time-word : TimeWord → String
time-word nowAdv = "now"
time-word thenAdv = "then"

private
  record Paradigm : Set where
    constructor forms
    field
      features : Agreement
      subject object reflexive-form : String

  paradigm : Pronoun → Paradigm
  paradigm iP     = forms (agr first  singular) "I"    "me"   "myself"
  paradigm youSgP = forms (agr second singular) "you"  "you"  "yourself"
  paradigm heP    = forms (agr third  singular) "he"   "him"  "himself"
  paradigm sheP   = forms (agr third  singular) "she"  "her"  "herself"
  paradigm itP    = forms (agr third  singular) "it"   "it"   "itself"
  paradigm weP    = forms (agr first  plural)   "we"   "us"   "ourselves"
  paradigm youPlP = forms (agr second plural)   "you"  "you"  "yourselves"
  paradigm theyP  = forms (agr third  plural)   "they" "them" "themselves"
  paradigm thisP  = forms (agr third singular) "this"  "this"  "itself"
  paradigm thatP  = forms (agr third singular) "that"  "that"  "itself"
  paradigm theseP = forms (agr third plural)   "these" "these" "themselves"
  paradigm thoseP = forms (agr third plural)   "those" "those" "themselves"

-- Local binding and finite agreement travel together. In particular a
-- singular gender-neutral human noun can select singular "themselves".
record Concord : Set where
  constructor concord
  field
    verb-agr : Agreement
    self-form : String
open Concord public

pronoun-concord : Pronoun → Concord
pronoun-concord p = concord (Paradigm.features (paradigm p)) (Paradigm.reflexive-form (paradigm p))

generic : Concord
generic = concord (agr third singular) (self-form (pronoun-concord theyP))

private
  noun-concord : ∀ {c} → Number → Noun c → Concord
  noun-concord plural _ = pronoun-concord theyP
  noun-concord singular friendN = generic
  noun-concord singular brotherN = pronoun-concord heP
  noun-concord singular sisterN = pronoun-concord sheP
  noun-concord singular boyN = pronoun-concord heP
  noun-concord singular manN = pronoun-concord heP
  noun-concord singular personN = generic
  noun-concord singular studentN = generic
  noun-concord singular singerN = generic
  noun-concord singular teacherN = generic
  noun-concord singular dentistN = generic
  noun-concord singular _ = pronoun-concord itP

wh-concord : WhPhrase → Concord
wh-concord who = generic
wh-concord what = pronoun-concord itP
wh-concord (which n _ x) = noun-concord n x

wh-nominal-concord : WhNominal → Concord
wh-nominal-concord (simple-wh w) = wh-concord w
wh-nominal-concord (whose n _ x) = noun-concord n x
wh-nominal-concord (amount-wh {c} _ x) = noun-concord (quantity-number c) x

fixed-concord : Fixed → Concord
fixed-concord johnName = pronoun-concord heP
fixed-concord benName = pronoun-concord heP
fixed-concord maryName = pronoun-concord sheP
fixed-concord tomName = pronoun-concord heP
fixed-concord patName = generic
fixed-concord colorRed = pronoun-concord itP

antecedent-concord : ∀ {u h} → Antecedent (NP referential) u h → Concord
antecedent-concord (common-head {n = n} _ _ x) = noun-concord n x
antecedent-concord (of-head {n = n} _ _ x _) = noun-concord n x
antecedent-concord (name-head f) = fixed-concord f

-- The speaker takes precedence over the addressee, in either order.
joined-concord : Person → Person → Concord
joined-concord first _ = pronoun-concord weP
joined-concord _ first = pronoun-concord weP
joined-concord second _ = pronoun-concord youPlP
joined-concord _ second = pronoun-concord youPlP
joined-concord third third = pronoun-concord theyP

referential-concord : NP referential → Concord
referential-concord (and-np x y) = joined-concord
  (Agreement.person (verb-agr (referential-concord x))) (Agreement.person (verb-agr (referential-concord y)))
referential-concord (apposed f _ _) = fixed-concord f
referential-concord (with-content {n = n} _ _ x _) = noun-concord n x
referential-concord (fixed f) = fixed-concord f
referential-concord (possessed _ n) = noun-concord singular n
referential-concord (common {n = n} _ _ x) = noun-concord n x
referential-concord (ranked {k = k} _ _ x _) = noun-concord k x
referential-concord (amount-noun {c} _ _ x) = noun-concord (quantity-number c) x
referential-concord (article-noun _ x) = noun-concord singular x
referential-concord this-one = pronoun-concord itP
referential-concord that-one = pronoun-concord itP
referential-concord (pre-modified {n = n} _ _ x) = noun-concord n x
referential-concord (post-modified {n = n} _ _ x _) = noun-concord n x
referential-concord (with-noun {n = n} _ _ x _) = noun-concord n x
referential-concord (of-noun {n = n} _ _ x _) = noun-concord n x
referential-concord (relative-np _ a _ _) = antecedent-concord a
referential-concord (to-modified {n = n} _ _ x _) = noun-concord n x
referential-concord (free-relative w _ _) = wh-concord w
referential-concord (pro p) = pronoun-concord p

subject-concord : ∀ {k} → NP k → Concord
subject-concord it = pronoun-concord itP
subject-concord anticipatory-it = pronoun-concord itP
subject-concord there = pronoun-concord itP
subject-concord (to-subject _) = generic
subject-concord (ing-subject _) = generic
-- The whole phrase is singular. A reflexive inside its gerund can
-- still refer to the owner (e.g. "My hobby is filming myself").
subject-concord (activity-name p _) =
  concord (agr third singular) (self-form (referential-concord (personal-np p)))
subject-concord {referential} x = referential-concord x

ing-concord : IngActor → Concord
ing-concord (genitive p) = referential-concord (personal-np p)
ing-concord (objective p) = referential-concord (personal-np p)

agreement : ∀ {k} → NP k → Agreement
agreement x = verb-agr (subject-concord x)

adjective-form : Adjective → String
adjective-form a = AdjectiveEntry.spelling (adjective-entry a)

degree-form : Degree → Gradable → String
degree-form tooDeg a = "too " ++ adjective-form a
degree-form enoughDeg a = adjective-form a ++ " enough"

frequency-words : Frequency → List String → List String
frequency-words neverAdv ws = "never" ∷ ws
frequency-words rarelyAdv ws = "rarely" ∷ ws
frequency-words seldomAdv ws = "seldom" ∷ ws
frequency-words hardlyEverAdv ws = "hardly" ∷ "ever" ∷ ws

-- Use the everyday postcopular pronoun (It was me who ...).
-- The cleft copula itself always agrees with singular it.
cleft-concord : Case → NP referential → Concord
cleft-concord accusative (pro iP) = concord (agr third singular) (self-form (pronoun-concord iP))
cleft-concord _ x = referential-concord x

cleft-prefix : ∀ {x d} → CleftMarker x d → List String
cleft-prefix cleft-that = "that" ∷ []
cleft-prefix (cleft-who _) = "who" ∷ []
cleft-prefix (cleft-whom _) = "whom" ∷ []
cleft-prefix cleft-zero = []

adverb-form : Adverb → String
adverb-form carefullyAdv = "carefully"
adverb-form quicklyAdv = "quickly"
adverb-form slowlyAdv = "slowly"

adverb-form fastAdv = "fast"
adverb-form wellAdv = "well"

private
  -- Keep the two inflected forms together. A periphrastic adjective
  -- repeats only more in a progressive comparison.
  record Degrees : Set where
    constructor degrees
    field
      comparative superlative repeated : String

  inflected : String → String → Degrees
  inflected c s = degrees c s (c ++ " and " ++ c)

  periphrastic : String → Degrees
  periphrastic x = degrees ("more " ++ x) ("most " ++ x) ("more and more " ++ x)

  adjective-degrees : Adjective → Degrees
  adjective-degrees a with AdjectiveEntry.grades (adjective-entry a)
  ... | inflected-pair c s = inflected c s
  ... | with-more = periphrastic (adjective-form a)

  adverb-degrees : Adverb → Degrees
  adverb-degrees fastAdv = inflected "faster" "fastest"
  adverb-degrees wellAdv = inflected "better" "best"
  adverb-degrees a = periphrastic (adverb-form a)

  scale-form : Comparison → String → String → String
  scale-form greater _ c = c
  scale-form equal-degree a _ = "as " ++ a
  scale-form no-greater _ c = "no " ++ c
  scale-form lesser a _ = "less " ++ a
  scale-form much-greater _ c = "much " ++ c
  scale-form twice-equal a _ = "twice as " ++ a

  open Degrees

comparison-marker : Comparison → String
comparison-marker equal-degree = "as"
comparison-marker twice-equal = "as"
comparison-marker _ = "than"

comparative-form superlative-form : Adjective → String
comparative-form a = comparative (adjective-degrees a)
superlative-form a = superlative (adjective-degrees a)

domain-form : Domain → String
domain-form contextual = ""
domain-form class-set = " in this class"
domain-form of-three = " of the three"

grade-form : Grade → Adjective → String
grade-form higher a = comparative-form a
grade-form increasing a = repeated (adjective-degrees a)
grade-form intensified a = scale-form much-greater (adjective-form a) (comparative-form a)
grade-form reduced-degree a = scale-form lesser (adjective-form a) (comparative-form a)
grade-form doubled a = scale-form twice-equal (adjective-form a) (comparative-form a)
grade-form (highest d) a = "the " ++ superlative-form a ++ domain-form d

comparison-start : Comparison → Adjective → String
comparison-start c a = scale-form c (adjective-form a) (comparative-form a)

comparison-form : Comparison → Adjective → String
comparison-form c a = comparison-start c a ++ " " ++ comparison-marker c

greater-form : Adjective → String
greater-form = comparison-form greater

adverb-higher adverb-highest : Adverb → String
adverb-higher a = comparative (adverb-degrees a)
adverb-highest a = superlative (adverb-degrees a)

adverb-start : Comparison → Adverb → String
adverb-start c a = scale-form c (adverb-form a) (adverb-higher a)

trend-form : Trend → String
trend-form moreT = "more"
trend-form lessT = "less"

quantity-form : ∀ {c} → Quantity c → String
quantity-form moreQ = "more"
quantity-form fewerQ = "fewer"
quantity-form lessQ = "less"
quantity-form asManyQ = "as many"
quantity-form asMuchQ = "as much"

quantity-marker : ∀ {c} → Quantity c → String
quantity-marker asManyQ = "as"
quantity-marker asMuchQ = "as"
quantity-marker _ = "than"

purpose-intro : PurposeIntro → String
purpose-intro inOrder = "in order"
purpose-intro soAs = "so as"

connector-form : Connector → String
connector-form (coordinate andC) = "and"
connector-form (coordinate orC) = "or"
connector-form (coordinate butC) = "but"
connector-form (subordinate becauseC) = "because"
connector-form (subordinate whenC) = "when"
connector-form (subordinate ifC) = "if"
connector-form (subordinate soThatC) = "so that"
connector-form (subordinate inOrderThatC) = purpose-intro inOrder ++ " that"

marker-form : PolarMarker → String
marker-form whether = "whether"
marker-form ifQ = "if"

private
  stem : ∀ {c} → Noun c → String
  stem (unitN hourU) = "hour"
  stem (unitN dayU) = "day"
  stem (unitN yearU) = "year"
  stem (unitN mileU) = "mile"
  stem (unitN meterU) = "meter"
  stem (unitN dollarU) = "dollar"
  stem partyN = "party"
  stem bookN = "book"
  stem problemN = "problem"
  stem appleN = "apple"
  stem computerN = "computer"
  stem chairN = "chair"
  stem hospitalN = "hospital"
  stem dentistN = "dentist"
  stem personN = "person"
  stem thingN = "thing"
  stem studentN = "student"
  stem streetN = "street"
  stem officeN = "office"
  stem singerN = "singer"
  stem teacherN = "teacher"
  stem penN = "pen"
  stem goalN = "goal"
  stem boyN = "boy"
  stem treeN = "tree"
  stem flowerN = "flower"
  stem manN = "man"
  stem telescopeN = "telescope"
  stem riverN = "river"
  stem deerN = "deer"
  stem throneN = "throne"
  stem castleN = "castle"
  stem waterN = "water"
  stem weatherN = "weather"
  stem timeN = "time"
  stem houseN = "house"
  stem roofN = "roof"
  stem eventN = "event"
  stem friendN = "friend"
  stem brotherN = "brother"
  stem sisterN = "sister"
  stem factN = "fact"
  stem ideaN = "idea"
  stem newsN = "news"
  stem scientistN = "scientist"

  plural-form : Noun count → String
  plural-form partyN = "parties"
  plural-form personN = "people"
  plural-form manN = "men"
  plural-form deerN = "deer"
  plural-form noun = stem noun ++ "s"

  -- The first pronounced word after the article determines a/an.
  article : Modifier → Noun count → String
  article (modified easyAdj) _ = "an "
  article (modified oldA) _ = "an "
  article plain eventN = "an "
  article plain ideaN = "an "
  article plain (unitN hourU) = "an "
  article plain officeN = "an "
  article plain appleN = "an "
  article _ _ = "a "

  modifier : Modifier → String
  modifier plain = ""
  modifier (modified a) = adjective-form a ++ " "

  counted : ∀ {c n} → NounNumber c n → Noun c → String
  counted manyCount x = plural-form x
  counted _ x = stem x

  indefinite-body : ∀ {c n} → NounNumber c n → (Noun count → String) → String → Noun c → String
  indefinite-body oneCount art m x = art x ++ m ++ stem x
  indefinite-body num _ m x = m ++ counted num x

  determined-noun : ∀ {c n} → Determiner c n → (Noun count → String) → String → Noun c → String
  determined-noun thisD art m x = "this " ++ m ++ stem x
  determined-noun thatD art m x = "that " ++ m ++ stem x
  determined-noun theD art m x = "the " ++ m ++ stem x
  determined-noun everyD art m x = "every " ++ m ++ stem x
  determined-noun aD art m x = art x ++ m ++ stem x
  determined-noun theseD art m x = "these " ++ m ++ plural-form x
  determined-noun thoseD art m x = "those " ++ m ++ plural-form x
  determined-noun thePluralD art m x = "the " ++ m ++ plural-form x
  determined-noun barePlural art m x = m ++ plural-form x
  determined-noun bareMass art m x = m ++ stem x
  determined-noun enoughPlural art m x = "enough " ++ m ++ plural-form x
  determined-noun enoughMass art m x = "enough " ++ m ++ stem x
  determined-noun bothThe art m x = "both the " ++ m ++ plural-form x
  determined-noun (allThe n) art m x = "all the " ++ m ++ counted n x
  determined-noun (halfThe n) art m x = "half the " ++ m ++ counted n x
  determined-noun (noD n) art m x = "no " ++ m ++ counted n x
  determined-noun (noSuchD n) art m x = "no such " ++ m ++ counted n x
  determined-noun (suchD n) art m x = "such " ++ indefinite-body n art m x

  nominal : ∀ {c n} → Determiner c n → Modifier → Noun c → String
  nominal d m = determined-noun d (article m) (modifier m)

rank-prefix : ∀ {n k} → Rank n k → String
rank-prefix top = "the"
rank-prefix one-of = "one of the"

rank-noun : Number → Noun count → String
rank-noun singular = stem
rank-noun plural = plural-form

numeral-form : Numeral → String
numeral-form oneNum = "one"
numeral-form twoNum = "two"
numeral-form threeNum = "three"
numeral-form fourNum = "four"
numeral-form fiveNum = "five"
numeral-form sixNum = "six"
numeral-form sevenNum = "seven"
numeral-form eightNum = "eight"
numeral-form nineNum = "nine"
numeral-form tenNum = "ten"

unit-form : ∀ {d} → Numeral → MeasureUnit d → String
unit-form n u = rank-noun (numeral-number n) (unitN u)

measure-form : ∀ {d} → Measure d → String
measure-form (measure n u) = numeral-form n ++ " " ++ unit-form n u

span-form : ∀ {d} → SpanForm → Measure d → String
span-form bare-span m = measure-form m
span-form for-span m = "for " ++ measure-form m

interval-form : MeasureUnit temporal → String
interval-form u = nominal everyD plain (unitN u)

difference-form : ∀ {d} → Measure d → Scale d → String
difference-form m s = measure-form m ++ " " ++ comparative-form (scale-adjective s)

amount-body : ∀ {c} → Modifier → Noun c → String
amount-body {count} = nominal barePlural
amount-body {mass} = nominal bareMass

-- With an intervening degree phrase, the article looks directly at
-- the noun. In such/what phrases it still looks at the modifier first.
article-body : Noun count → String
article-body = nominal aD plain

article-degree : ∀ {A} → ArticleDegree A → String
article-degree (soArt a) = "so " ++ adjective-form a
article-degree (tooArt a) = degree-form tooDeg a
article-degree (asArt a _) = "as " ++ adjective-form a
article-degree (noLessArt _) = "no less"

front-degree-form : FrontDegree → String
front-degree-form (whatArt n m x) = "what " ++ indefinite-body n (article m) (modifier m) x
front-degree-form (howArt a x) = "how " ++ adjective-form a ++ " " ++ article-body x
front-degree-form (howeverArt a x) = "however " ++ adjective-form a ++ " " ++ article-body x
front-degree-form (howAdj a) = "how " ++ adjective-form a
front-degree-form (howAdv a) = "how " ++ adverb-form a

relative-form : ∀ {h} → Relativizer h → String
relative-form whoR = "who"
relative-form whichR = "which"
relative-form thatR = "that"

supplement-marker : HeadClass → String
supplement-marker personal = "who"
supplement-marker nonpersonal = "which"

prep-relative : HeadClass → String
prep-relative personal = "whom"
prep-relative nonpersonal = "which"

question-adverb : QuestionAdverb → String
question-adverb whereQ = "where"
question-adverb whenQ = "when"
question-adverb whyQ = "why"
question-adverb howQ = "how"
question-adverb howLongQ = "how long"
question-adverb howFarQ = "how far"

relative-adverb : RelativeAdverb → String
relative-adverb whereR = question-adverb whereQ
relative-adverb whenR = question-adverb whenQ

particle-word : ParticleVerb → String
particle-word (paired upPart _) = "up"
particle-word (paired onPart _) = "on"
particle-word (paired offPart _) = "off"

prep-word : PrepVerb → String
prep-word goToV = "to"
prep-word talkToV = "to"
prep-word sitOnV = "on"
prep-word swimInV = "in"
prep-word liveInV = "in"
prep-word standOnV = "on"
prep-word lookAtV = "at"

path-form : PrepPath → String
path-form simple-path = ""
path-form (via-noun n) = nominal theD plain n ++ " of "

fronted-form : HeadClass → PrepVerb → PrepPath → String
fronted-form h v p = prep-word v ++ " " ++ path-form p ++ prep-relative h

declarative-prefix : DeclarativeMarker → List String
declarative-prefix thatC = "that" ∷ []
declarative-prefix zeroC = []

wh-agreement : WhPhrase → Agreement
wh-agreement w = verb-agr (wh-concord w)

-- Only the first word takes -ever, even in "whichever old books".
wh-words : (String → String) → WhPhrase → String
wh-words mark who = mark "who"
wh-words mark what = mark "what"
wh-words mark (which singular m n) = mark "which" ++ " " ++ modifier m ++ stem n
wh-words mark (which plural m n) = mark "which" ++ " " ++ modifier m ++ plural-form n

wh-form : WhPhrase → String
wh-form = wh-words (λ s → s)

amount-question-form : Countability → String
amount-question-form count = "how many"
amount-question-form mass = "how much"

wh-nominal-form : WhNominal → String
wh-nominal-form (simple-wh w) = wh-form w
wh-nominal-form (whose n m x) = "whose " ++ modifier m ++ rank-noun n x
wh-nominal-form (amount-wh {c} m x) = amount-question-form c ++ " " ++ amount-body m x

-- With a pied-piped preposition use the formal objective form.
prep-wh-form : WhNominal → String
prep-wh-form (simple-wh who) = "whom"
prep-wh-form w = wh-nominal-form w

fronted-question-form : PrepVerb → PrepPath → WhNominal → String
fronted-question-form v path w = prep-word v ++ " " ++ path-form path ++ prep-wh-form w

ever-word : EverMarker → String → String
ever-word suffix-ever s = s ++ "ever"
ever-word no-matter s = "no matter " ++ s

ever-form : EverMarker → WhPhrase → String
ever-form m = wh-words (ever-word m)

circumstance-form : EverMarker → Circumstance → String
circumstance-form m timeAdv = ever-word m "when"
circumstance-form suffix-ever placeAdv = "wherever"
circumstance-form no-matter placeAdv = "no matter where"
circumstance-form m wayAdv = ever-word m "how"

ever-degree-form : EverMarker → (p : FrontDegree) → how-front p ≡ true → String
ever-degree-form no-matter p _ = "no matter " ++ front-degree-form p
ever-degree-form suffix-ever (howArt a n) _ = front-degree-form (howeverArt a n)
ever-degree-form suffix-ever (howAdj a) _ = "however " ++ adjective-form a
ever-degree-form suffix-ever (howAdv a) _ = "however " ++ adverb-form a

-- The first verb carries tense and agreement. All others take the form
-- selected immediately to their left.
private
  inflect : Tense → Agreement → VerbForm → String → String → String → String → String → String
  inflect _ _ bare base _ _ _ _ = base
  inflect _ _ ing _ _ _ continuous _ = continuous
  inflect _ _ participle _ _ _ _ past-form = past-form
  inflect past _ finite _ _ preterite _ _ = preterite
  inflect present (agr third singular) finite _ third-sg _ _ _ = third-sg
  inflect present _ finite base _ _ _ _ = base

be-form : Tense → Agreement → VerbForm → String
be-form _ _ bare = "be"
be-form _ _ ing = "being"
be-form _ _ participle = "been"
be-form present (agr first singular) finite = "am"
be-form present (agr third singular) finite = "is"
be-form present _ finite = "are"
be-form past (agr second _) finite = "were"
be-form past (agr _ plural) finite = "were"
be-form past _ finite = "was"

module _ (t : Tense) (a : Agreement) (f : VerbForm) where
  private
    word = inflect t a f

  have-form : String
  have-form = word "have" "has" "had" "having" "had"

  measure-verb-form : ∀ {d} → MeasureVerb d → String
  measure-verb-form costV = word "cost" "costs" "cost" "costing" "cost"

  lexical-form : ∀ {v} → VerbUse v → String
  lexical-form u with use-forms u
  ... | conjugation b s p ingWord pp = word b s p ingWord pp

  unary-form : Unary → String
  unary-form (lexical-sv u) = lexical-form u
  unary-form passV = word "pass" "passes" "passed" "passing" "passed"
  unary-form walkV = word "walk" "walks" "walked" "walking" "walked"
  unary-form winV = word "win" "wins" "won" "winning" "won"
  unary-form happenV = word "happen" "happens" "happened" "happening" "happened"
  unary-form stayV = word "stay" "stays" "stayed" "staying" "stayed"
  unary-form giveUpV = word "give" "gives" "gave" "giving" "given" ++ " up"
  unary-form liveV = word "live" "lives" "lived" "living" "lived"
  unary-form permitV = word "permit" "permits" "permitted" "permitting" "permitted"
  unary-form singV = word "sing" "sings" "sang" "singing" "sung"
  unary-form understandV = word "see" "sees" "saw" "seeing" "seen"
  unary-form learnV = word "learn" "learns" "learned" "learning" "learned"
  unary-form runV = word "run" "runs" "ran" "running" "run"
  unary-form fallV = word "fall" "falls" "fell" "falling" "fallen"
  unary-form sleepV = word "sleep" "sleeps" "slept" "sleeping" "slept"
  unary-form favoriteColorV = "his favorite color"

  transfer-form : ∀ {d} → Transfer d → String
  transfer-form showV = word "show" "shows" "showed" "showing" "shown"
  transfer-form giveV = word "give" "gives" "gave" "giving" "given"
  transfer-form explainV = word "explain" "explains" "explained" "explaining" "explained"

  particle-stem : ParticleVerb → String
  particle-stem (paired _ u) = lexical-form u

  binary-form : Binary → String
  binary-form (phrasal v) = particle-stem v ++ " " ++ particle-word v
  binary-form knowObjectV = word "know" "knows" "knew" "knowing" "known"
  binary-form surpriseV = word "surprise" "surprises" "surprised" "surprising" "surprised"
  binary-form recommendV = word "recommend" "recommends" "recommended" "recommending" "recommended"
  binary-form chooseV = word "choose" "chooses" "chose" "choosing" "chosen"
  binary-form faceV = word "face" "faces" "faced" "facing" "faced"
  binary-form (lexical-svo u) = lexical-form u
  binary-form mentionV = word "mention" "mentions" "mentioned" "mentioning" "mentioned"
  binary-form examineV = word "examine" "examines" "examined" "examining" "examined"
  binary-form writeV = word "write" "writes" "wrote" "writing" "written"
  binary-form breakV = word "break" "breaks" "broke" "breaking" "broken"
  binary-form fixV = word "fix" "fixes" "fixed" "fixing" "fixed"
  binary-form thankV = word "thank" "thanks" "thanked" "thanking" "thanked"
  binary-form eatV = word "eat" "eats" "ate" "eating" "eaten"
  binary-form seeV = unary-form understandV
  binary-form hearV = word "hear" "hears" "heard" "hearing" "heard"
  binary-form crossV = word "cross" "crosses" "crossed" "crossing" "crossed"
  binary-form persuadeNPV = word "persuade" "persuades" "persuaded" "persuading" "persuaded"
  binary-form (transfer v) = transfer-form v

  -- The direct object (including a reflexive) precedes a final particle.
  with-object : Binary → String → String
  with-object (phrasal v) y = particle-stem v ++ " " ++ y ++ " " ++ particle-word v
  with-object v y = binary-form v ++ " " ++ y

  predicator-form : ∀ {c} → ObjectPredicator c → String
  predicator-form findV = word "find" "finds" "found" "finding" "found"
  predicator-form seeAsV = binary-form seeV
  predicator-form makeV = word "make" "makes" "made" "making" "made"
  predicator-form keepV = word "keep" "keeps" "kept" "keeping" "kept"
  predicator-form (lexical-svoc u) = lexical-form u

  event-form : EventVerb → String
  event-form seeEvent = binary-form seeV
  event-form hearEvent = binary-form hearV
  event-form makeEvent = predicator-form {adjective-C} makeV
  event-form letEvent = word "let" "lets" "let" "letting" "let"
  event-form haveEvent = have-form

  rain-form : String
  rain-form = word "rain" "rains" "rained" "raining" "rained"

  link-form : LinkVerb → String
  link-form v with linkFrame v
  ... | link-entry b s p i pp _ _ _ = word b s p i pp

  prep-stem : PrepVerb → String
  prep-stem lookAtV = link-form lookV
  prep-stem goToV = unary-form goV
  prep-stem talkToV = word "talk" "talks" "talked" "talking" "talked"
  prep-stem sitOnV = word "sit" "sits" "sat" "sitting" "sat"
  prep-stem swimInV = word "swim" "swims" "swam" "swimming" "swum"
  prep-stem liveInV = unary-form liveV
  prep-stem standOnV = word "stand" "stands" "stood" "standing" "stood"

  prep-form : PrepVerb → String
  prep-form v = prep-stem v ++ " " ++ prep-word v

  raiser-form : SubjectRaiser → String
  raiser-form seemV = word "seem" "seems" "seemed" "seeming" "seemed"
  raiser-form likelyA = "likely"
  raiser-form haveToV = have-form
  raiser-form needToV = word "need" "needs" "needed" "needing" "needed"

  object-raiser-form : ObjectRaiser → String
  object-raiser-form expectV = word "expect" "expects" "expected" "expecting" "expected"
  object-raiser-form believeV = word "believe" "believes" "believed" "believing" "believed"

  complement-form : ∀ {c} → ComplementPredicate c → String
  complement-form thinkV = word "think" "thinks" "thought" "thinking" "thought"
  complement-form sayV = word "say" "says" "said" "saying" "said"
  complement-form knowV = binary-form knowObjectV
  complement-form believe-thatV = object-raiser-form believeV
  complement-form know-thatV = complement-form knowV
  complement-form askV = word "ask" "asks" "asked" "asking" "asked"
  complement-form wonderV = word "wonder" "wonders" "wondered" "wondering" "wondered"
  complement-form tryV = word "try" "tries" "tried" "trying" "tried"
  complement-form try-ingV = complement-form tryV
  complement-form wantV = word "want" "wants" "wanted" "wanting" "wanted"
  complement-form eagerA = "eager"
  complement-form readyA = "ready"
  complement-form ableA = "able"
  complement-form dareV = word "dare" "dares" "dared" "daring" "dared"
  complement-form mindV = word "mind" "minds" "minded" "minding" "minded"
  complement-form enjoyV = word "enjoy" "enjoys" "enjoyed" "enjoying" "enjoyed"

  object-controller-form : ObjectController → String
  object-controller-form persuadeV = binary-form persuadeNPV
  object-controller-form requestV = complement-form askV
  object-controller-form tellV = word "tell" "tells" "told" "telling" "told"

pre-form : PreParticiple → String
pre-form p with pre-source p
... | active-ing v = unary-form present (agr third singular) ing v
... | result-en v = unary-form present (agr third singular) participle v
... | passive-en v = binary-form present (agr third singular) participle v

fixed-form : Fixed → String
fixed-form johnName = "John"
fixed-form maryName = "Mary"
fixed-form benName = "Ben"
fixed-form tomName = "Tom"
fixed-form patName = "Pat"
fixed-form colorRed = "the color red"

possessive-form : PersonalRef → String
possessive-form iRef = "my"
possessive-form youSgRef = "your"
possessive-form youPlRef = "your"
possessive-form heRef = "his"
possessive-form sheRef = "her"
possessive-form itRef = "its"
possessive-form weRef = "our"
possessive-form theyRef = "their"
possessive-form (name-ref n) = fixed-form n ++ "'s"

activity-form : ActivityNoun → String
activity-form hobbyN = "hobby"
activity-form jobN = "job"

np-head : ∀ {k} → Case → NP k → String
np-head c (and-np x _) = np-head c x
np-head _ it = "it"
np-head _ anticipatory-it = "it"
np-head _ there = "there"
np-head nominative (pro p) = Paradigm.subject (paradigm p)
np-head accusative (pro p) = Paradigm.object (paradigm p)
np-head _ (apposed f _ _) = fixed-form f
np-head _ (with-content d m x _) = nominal d m x
np-head _ (fixed n) = fixed-form n
np-head _ (possessed p n) = possessive-form p ++ " " ++ stem n
np-head _ (common d m x) = nominal d m x
np-head _ (ranked {n} r a x d) =
  rank-prefix r ++ " " ++ superlative-form a ++ " " ++ rank-noun n x ++ domain-form d
np-head _ (amount-noun q m x) = quantity-form q ++ " " ++ amount-body m x
np-head _ (article-noun p x) = article-degree p ++ " " ++ article-body x
np-head _ this-one = "this one"
np-head _ that-one = "that one"
-- All currently licensed pre-nominal participles start with a consonant.
np-head _ (pre-modified d p x) = determined-noun d (λ _ → "a ") (pre-form p ++ " ") x
np-head _ (post-modified d m x _) = nominal d m x
np-head _ (with-noun d m x _) = nominal d m x
np-head _ (free-relative w _ _) = ever-form suffix-ever w
np-head _ (of-noun d m x _) = nominal d m x
np-head _ (relative-np _ (common-head d m x) _ _) = nominal d m x
np-head _ (relative-np _ (of-head d m x _) _ _) = nominal d m x
np-head _ (relative-np _ (name-head f) _ _) = fixed-form f
np-head _ (to-modified d m x _) = nominal d m x
np-head _ (activity-name p n) = possessive-form p ++ " " ++ activity-form n
-- A gerund has no separate introductory marker.
np-head _ (ing-subject _) = ""
np-head _ (to-subject (nominal-infinitive implicit-subject (to-form not-to _) _)) = "not"
np-head _ (to-subject (nominal-infinitive implicit-subject _ _)) = "to"
np-head _ (to-subject (nominal-infinitive (for-subject _) _ _)) = "for"

secondary-form : Secondary → String
secondary-form (secondary-adj a _) = adjective-form a
secondary-form (secondary-noun num m n) = np-head accusative (secondary-np num m n)

tough-form : ToughAdjective → String
tough-form difficultA = adjective-form difficultAdj
tough-form easyA = adjective-form easyAdj
tough-form hardA = "hard"
tough-form dangerousA = "dangerous"

clause-adjective-form : ClauseAdjective → String
clause-adjective-form funA = "fun"
clause-adjective-form importantA = "important"
clause-adjective-form possibleA = "possible"
clause-adjective-form (toughClause a) = tough-form a

finite-adjective-form : FiniteAdjective → String
finite-adjective-form clearThat = "clear"
finite-adjective-form obviousThat = "obvious"
finite-adjective-form importantThat = clause-adjective-form importantA
finite-adjective-form possibleThat = clause-adjective-form possibleA
finite-adjective-form likelyThat = raiser-form present (agr third singular) bare likelyA

gradable-form : Gradable → String
gradable-form = adjective-form

modal-form : Tense → Modal → String
modal-form present canM = "can"
modal-form past canM = "could"
modal-form present willM = "will"
modal-form past willM = "would"
modal-form present mayM = "may"
modal-form past mayM = "might"
modal-form _ mustM = "must"
modal-form _ shallM = "shall"
modal-form _ shouldM = "should"
modal-form _ oughtM = "ought"
modal-form _ needM = raiser-form present (agr third singular) bare needToV
modal-form _ dareM = complement-form present (agr third singular) bare dareV

amount-verb : Tense → Agreement → VerbForm → AmountHead → String
amount-verb t a f possessed-amount = have-form t a f
amount-verb t a f (object-amount v) = binary-form t a f v

aux-form : ∀ {f g} → Tense → Agreement → Auxiliary f g → String
aux-form present (agr third singular) support = "does"
aux-form present _ support = "do"
aux-form past _ support = "did"
aux-form t _ (modal m) = modal-form t m
aux-form {f} t a perfect-have = have-form t a f
aux-form {f} t a progressive-be = be-form t a f
aux-form {f} t a passive-be = be-form t a f
