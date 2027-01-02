{-# OPTIONS --safe #-}
module English.Parse where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Char using (Char; primToLower)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primStringEquality)
open import English.Syntax
open import English.Morphology
open import English.Linearize
open import English.Contractions public using (Apostrophe; ascii; curly; Spelling; unchanged; attach-aux;
                                              contract-not; inverted-negative; curly-possessive; Segment)
open import English.Contractions using (Reduction; attached; negated; reductions; short-form; words-of; tokens; word-parts; prepare;
                                       at-verb; variants; spelling; spell-as; segments)

record Analysis : Set where
  constructor written
  field
    tree : Sentence
    form : ClauseForm tree
    edits : List Spelling

pattern analysis s f = written s f []

expanded : Analysis → Analysis
expanded (written s f _) = analysis s f

reproduce : Analysis → String
reproduce (written s f edits) = spell-as s f edits

wording : Analysis → List Segment
wording (written s f edits) = segments s f edits

-- A checkpoint describes one path through this grammar. It is not
-- a judgment that the input is ungrammatical in English.
data Expectation : Set where
  quote-boundary quote-capital quote-endmark quote-kind quote-close : Expectation
  imperative-base command-number : Expectation
  final-punctuation single-space initial-capital : Expectation
  apposition-comma content-that relative-comma whom-subject : Expectation
  amount-head amount-order : Countability → Expectation
  whose-head prep-question-np repeated-prep pp-order : Expectation
  prep-selection prep-position : PrepVerb → Expectation
  particle-order fronted-particle : ParticleVerb → Expectation
  particle-required : Expectation
  aside-marker pp-marker : HeadClass → Expectation
  ever-site ever-comma ever-noun no-matter-np : Expectation
  exclamation-start what-degree how-degree : Expectation
  degree-order : Mood → Expectation
  adverb-order : Expectation
  adverb-agreement : Agreement → Expectation
  adverb-conflict : QuestionAdverb → Expectation
  conjunct-np conjunct-case : Case → Expectation
  subject-np object-np noun-tail be-complement : Expectation
  quantity-number-error rank-number comparison-degree comparison-case comparison-than comparison-as paired-comparison : Expectation
  comparison-aux : Head → Expectation
  measure-number : Dimension → Number → Expectation
  measure-unit : Dimension → Number → Expectation
  measure-adjective : Dimension → Expectation
  price-required every-interval : Expectation
  link-complement : LinkVerb → Expectation
  state-position : Expectation
  excluded-state unassessed-state : Adjective → Expectation
  enough-position such-article degree-article standard-as standard-than : Expectation
  finite-verb negative-agreement inverted-agreement check-wh-subject : Agreement → Expectation
  selected-verb : VerbForm → Expectation
  event-start passive-start : EventVerb → Expectation
  missing-as unexpected-as ecm-case finite-case : Expectation
  infinitival-evaluation : ClauseAdjective → Expectation
  check-consequent : Placement → Nat → Expectation
  remote-consequent contracted-d conditional-comma negative-inversion : Expectation
  cleft-subject-marker cleft-person emphatic-verb : Expectation
  purpose-main finite-purpose-subject negative-to : Expectation
  purpose-link : PurposeIntro → Expectation
  required-object required-gap infinitive-to to-or-for gerund-start participle-start embedded-order clause-end : Expectation
  relative-marker : HeadClass → Expectation

data Diagnostic : Set where
  stopped : (consumed remaining : List String) → Expectation → Diagnostic

data ParseResult : Set where
  analyses : List Analysis → ParseResult
  unknown-word : String → ParseResult
  rejected : Diagnostic → ParseResult

-- Tests for syntactic rejection must not pass for vocabulary failures.
known-rejection : ParseResult → Bool
known-rejection (rejected _) = true
known-rejection _ = false

private
  medial : String → String
  medial w = w

  infixr 5 _++_
  _++_ : ∀ {A : Set} → List A → List A → List A
  [] ++ ys = ys
  (x ∷ xs) ++ ys = x ∷ (xs ++ ys)

  map : ∀ {A B : Set} → (A → B) → List A → List B
  map f [] = []
  map f (x ∷ xs) = f x ∷ map f xs

  concatMap : ∀ {A B : Set} → (A → List B) → List A → List B
  concatMap f [] = []
  concatMap f (x ∷ xs) = f x ++ concatMap f xs

  -- Continue with the unconsumed tokens for every matching lexical entry.
  consume : ∀ {B : Set} → List String → List String → (List String → List B) → List B
  consume [] input next = next input
  consume (_ ∷ _) [] next = []
  consume (w ∷ ws) (x ∷ xs) next with primStringEquality w x
  ... | false = []
  ... | true = consume ws xs next

  choose : ∀ {A B : Set} → List A → (A → String) → List String →
           (A → List String → List B) → List B
  choose entries spell input next =
    concatMap (λ x → consume (tokens (spell x)) input (next x)) entries

  with-determiners : ∀ {B : Set} → (∀ {c n} → Determiner c n → List B) → List B
  with-determiners build =
    build (thisD {count}) ++ build (thatD {count}) ++ build (theD {count}) ++
    build aD ++ build everyD ++ build theseD ++ build thoseD ++ build thePluralD ++ build barePlural ++
    build (thisD {mass}) ++ build (thatD {mass}) ++ build (theD {mass}) ++ build bareMass

  lower : String → String
  lower w = primStringFromList (map primToLower (primStringToList w))

  with-numbers : ∀ {B : Set} → (∀ {c n} → NounNumber c n → List B) → List B
  with-numbers build = build oneCount ++ build manyCount ++ build uncounted

  -- Both such and exclamative what precede the same indefinite body.
  -- Inspect the article only for lookahead. Generation checks a/an.
  after-article : List String → List String
  after-article ("a" ∷ ws) = ws
  after-article ("an" ∷ ws) = ws
  after-article ws = ws

  nominal-bodies : ∀ {c} {B : Set} → (Modifier → Noun c → B) → List String → List B
  nominal-bodies {c} build ws = map (build plain) (nouns c) ++
    choose adjectives adjective-form ws (λ a _ → map (build (modified a)) (nouns c))

  -- Generate the same fronted phrases for fragments, complete clauses,
  -- and embedded questions. The continuation checks their exact extent.
  front-candidates : String → List String → List FrontDegree
  front-candidates "what" ws =
    with-numbers (λ num → nominal-bodies (whatArt num) (after-article ws))
  front-candidates "how" ws =
    choose adjectives adjective-form ws (λ a _ → map (howArt a) (nouns count) ++ (howAdj a ∷ [])) ++
    choose adverbs adverb-form ws (λ a _ → howAdv a ∷ [])
  front-candidates "however" ws =
    choose adjectives adjective-form ws (λ a _ → map (howeverArt a) (nouns count))
  front-candidates _ _ = []

  -- Hand the rest of the input to the adjective or participle reader
  -- at the position immediately after the determiner and article.
  extra-nominals : String → List String → List (NP referential)
  extra-nominals w rest = select w rest
    where
    build : ∀ {c n} → Determiner c n → List String → List (NP referential)
    build {c} d ws = nominal-bodies (common d) ws ++
      choose pre-participles pre-form ws (λ p _ → map (pre-modified d p) (nouns c))

    any-number : (∀ {c n} → NounNumber c n → Determiner c n) → List String → List (NP referential)
    any-number d ws = with-numbers (λ num → build (d num) ws)

    after-the : List String → List String
    after-the ("the" ∷ ws) = ws
    after-the ws = ws

    rank-candidates : ∀ {n k} → Rank n k → List String → List (NP referential)
    rank-candidates r ws = choose adjectives superlative-form ws λ a _ →
      concatMap (λ x → map (ranked r a x) domains) (nouns count)

    select : String → List String → List (NP referential)
    select "the" ws = rank-candidates (top {singular}) ws ++ rank-candidates (top {plural}) ws
    select "one" ("of" ∷ "the" ∷ ws) = rank-candidates one-of ws
    select "more" ws = nominal-bodies (amount-noun (moreQ {count})) ws ++
                       nominal-bodies (amount-noun (moreQ {mass})) ws
    select "as" ("many" ∷ ws) = nominal-bodies (amount-noun asManyQ) ws
    select "as" ("much" ∷ ws) = nominal-bodies (amount-noun asMuchQ) ws
    select "fewer" ws = nominal-bodies (amount-noun fewerQ) ws
    select "less" ws = nominal-bodies (amount-noun lessQ) ws
    select "enough" ws = build enoughPlural ws ++ build enoughMass ws
    select "such" ws = any-number suchD (after-article ws)
    select "no" ("such" ∷ ws) = any-number noSuchD ws
    select "no" ws = any-number noD ws
    select "both" ws = build bothThe (after-the ws)
    select "half" ws = any-number halfThe (after-the ws)
    select "all" ws = any-number allThe (after-the ws)
    select _ _ = []

  -- Only expand an adjective or a possessor when its word is present.
  -- The complete spelling is checked below, including case and a/an.
  nominal-candidates : List String → List (NP referential)
  nominal-candidates [] = []
  nominal-candidates (w ∷ ws) = atomic-nominals ++
    with-determiners (build plain) ++ concatMap modified-nps adjectives ++
    concatMap possessives personal-refs ++ extra-nominals (lower w) ws
    where
    build : Modifier → ∀ {c n} → Determiner c n → List (NP referential)
    build m {c} d = map (common d m) (nouns c)

    modified-nps : Adjective → List (NP referential)
    modified-nps a with primStringEquality (lower w) (adjective-form a)
    ... | true = with-determiners (build (modified a))
    ... | false = consume (adjective-form a ∷ []) ws (λ _ → with-determiners (build (modified a)))

    possessives : PersonalRef → List (NP referential)
    possessives p with tokens (possessive-form p)
    ... | [] = []
    ... | owner ∷ _ with primStringEquality (lower w) (lower owner)
    ...   | true = map (possessed p) (nouns count)
    ...   | false = []

  -- A single participle can start a bare NP or follow a determiner.
  -- Only expand its noun inventory if the participle is actually present.
  pre-nominals : List String → List (NP referential)
  pre-nominals [] = []
  pre-nominals (w ∷ ws) = concatMap candidates pre-participles
    where
    build : PreParticiple → ∀ {c n} → Determiner c n → List (NP referential)
    build p {c} d = map (pre-modified d p) (nouns c)

    candidates : PreParticiple → List (NP referential)
    candidates p with primStringEquality (lower w) (pre-form p)
    ... | true = with-determiners (build p)
    ... | false = consume (pre-form p ∷ []) ws (λ _ → with-determiners (build p))

  plain-binaries binaries : List Binary
  plain-binaries = binary-lexicon ++ map transfer (transfers alternating) ++ map transfer (transfers to-only)
  binaries = plain-binaries ++ map phrasal particle-verbs

  modals : (t : Tense) → List (Modality t)
  modals present = with-modal canM ∷ with-modal willM ∷ with-modal mayM ∷
    with-modal mustM ∷ with-modal shallM ∷ with-modal shouldM ∷
    with-modal oughtM ∷ with-modal needM ∷ with-modal dareM ∷ []
  modals past = with-modal canM ∷ with-modal willM ∷ with-modal mayM ∷ []

  aspects : List Aspect
  aspects = simple-aspect ∷ progressive ∷ perfect ∷ perfect-progressive ∷ []

  connectors : List Connector
  connectors = map coordinate coordinators ++ map subordinate subordinators

  polar-markers : List PolarMarker
  polar-markers = whether ∷ ifQ ∷ []

  -- A bare wh-phrase is licensed by "no matter" only in an adjunct.
  -- Look ahead before trying number, modifier and noun combinations.
  ever-heads : EverMarker → String → List String → List WhPhrase
  ever-heads m lead rest =
    choose (who ∷ what ∷ []) (wh-words mark) (lead ∷ []) (λ w _ → w ∷ []) ++
    consume (mark "which" ∷ []) (lead ∷ []) (λ _ →
      nominal-bodies (which singular) rest ++ nominal-bodies (which plural) rest)
    where
    stem : EverMarker → String → String
    stem suffix-ever = ever-word suffix-ever
    stem no-matter = λ s → s
    mark = stem m

  -- Only try modal chains whose finite word could match. The ordinary
  -- verb branch must remain open, e.g. for lexical need and dare.
  -- Keep every expansion of a shared spelling, not just the first one.
  leads : List Reduction → List String → List String → List String
  leads (r ∷ rs) _ _ = map full-form (r ∷ rs)
    where
    full-form : Reduction → String
    full-form (negated _ full) = full
    full-form (attached _ full) = full
  leads [] (w ∷ _) _ = lower w ∷ []
  leads [] [] ("cannot" ∷ _) = "can" ∷ []
  leads [] [] (w ∷ _) = w ∷ []
  leads [] [] [] = []

  modal-words : ∀ {t} → Modality t → List String
  modal-words no-modal = []
  modal-words {t} (with-modal m) = modal-form t m ∷ []

  matches : ∀ {A : Set} → (A → Bool) → List A → Bool
  matches p [] = false
  matches p (x ∷ xs) with p x
  ... | true = true
  ... | false = matches p xs

  -- Do not start a subject search behind a supposed auxiliary such as
  -- "Where" or the adjective of "How difficult ...". Otherwise a failed
  -- NP can obscure the order error and the degree reading.
  front-agrees : List String → Agreement → Bool
  front-agrees [] _ = true
  front-agrees front a = matches (λ w → matches (primStringEquality w) forms)
    (leads (at-verb front []) front [])
    where
    finite-words : Tense → List String
    finite-words t = be-form t a finite ∷ have-form t a finite ∷ aux-form t a support ∷
      concatMap modal-words (modals t)
    forms = finite-words present ++ finite-words past

  can-invert : List String → Bool
  can-invert [] = true
  can-invert front = matches (front-agrees front)
    (agr third singular ∷ agr first singular ∷ agr third plural ∷ [])

  License : Set
  License = ∀ {t} → Polarity → Modality t → Bool

  inflections : License → List String → List Inflection
  inflections allow words = at-tense present ++ at-tense past
    where
    forms : ∀ {t} → Polarity → Modality t → List Inflection
    forms {t} p m with allow p m
    ... | false = []
    ... | true = map (infl t p m) aspects

    at-tense : (t : Tense) → List Inflection
    at-tense t = concatMap (λ p → forms {t} p no-modal ++
      concatMap (λ m → concatMap (λ w → consume (modal-words m) (w ∷ []) (λ _ → forms p m)) words)
        (modals t))
      (positive ∷ negative ∷ [])

  reverse : List String → List String → List String
  reverse [] acc = acc
  reverse (w ∷ ws) acc = reverse ws (w ∷ acc)

  length : List String → Nat
  length [] = zero
  length (_ ∷ ws) = suc (length ws)

-- The successful search never builds a trace. On failure, the same
-- grammar is run with checkpoints instead of accepting analyses.
Note : Set → Set
Note A = Expectation → List String → List A

private
  ignore : ∀ {A} → Note A
  ignore _ _ = []

module Search (Result : Set) (note : Note Result) where
  Next : Set
  Next = List String → List Result

  FinishVP : SubjectKind → Set
  FinishVP k = ∀ {g} → VP k g → Next

  FinishClause : Set
  FinishClause = ∀ {k} → NP k → Inflection → FinishVP k

  FinishNP : Set
  FinishNP = NP referential → Next

  ReadVP : Set
  ReadVP = (k : SubjectKind) → Tense → Concord → Head → VerbForm →
           List String → FinishVP k → List Result

  -- Each recursive descent into a VP or NP uses the smaller grammar.
  record Grammar : Set where
    constructor grammar
    field
      vp : ReadVP
      np : Case → (String → String) → List String → FinishNP → List Result
  open Grammar

  object : Grammar → List String → FinishNP → List Result
  object read input next = note object-np input ++ np read accusative medial input next

  closed-only : ∀ {k} → (VP k closed → Next) → FinishVP k
  closed-only next {closed} v = next v
  closed-only next {direct-object} v = note required-object
  closed-only next {prep-object} v = note required-object

  open-only : ∀ {k} → (∀ {g} → NonSubject g → VP k g → Next) → FinishVP k
  open-only next {closed} v = note required-gap
  open-only next {direct-object} v = next direct v
  open-only next {prep-object} v = next prep v

  -- A pronoun is objective as an NP standard and nominative when it
  -- controls an overt auxiliary in a reduced comparison clause.
  read-standard : Grammar → Head → List String → (Standard (NP referential) → Next) → List Result
  read-standard read h input finish =
    object read input (λ y rest → finish (nominal-standard y) rest ++ pronoun y rest) ++
    np read nominative medial input (λ y rest →
      note (comparison-aux h) rest ++ choose (present ∷ past ∷ []) (λ t → standard-aux h t (agreement y))
        rest (λ t → finish (clause-standard y t)))
    where
    pronoun : NP referential → Next
    pronoun x@(pro _) rest with primStringEquality (np-form nominative x) (np-form accusative x)
    ... | true = []
    ... | false = choose (present ∷ past ∷ []) (λ t → standard-aux h t (agreement x)) rest
      (λ _ _ → note comparison-case rest)
    pronoun _ _ = []

  with-standard : Grammar → Head → Comparison → List String →
                  (Standard (NP referential) → Next) → List Result
  with-standard read h c ws finish = note (expected c) ws ++
    consume (comparison-marker c ∷ []) ws (λ tail → read-standard read h tail finish)
    where
    expected : Comparison → Expectation
    expected equal-degree = comparison-as
    expected twice-equal = comparison-as
    expected _ = comparison-than

  -- Report doubled comparison marking at the second word.
  inflected-degree : Next
  inflected-degree ws = choose adjectives comparative-form ws (λ _ _ → note comparison-degree ws) ++
    choose adverbs adverb-higher ws (λ _ _ → note comparison-degree ws)

  degree-conflict : Next
  degree-conflict ("more" ∷ rest) = inflected-degree rest
  degree-conflict ("as" ∷ rest) = inflected-degree rest
  degree-conflict ("the" ∷ "most" ∷ rest) =
    choose adjectives superlative-form rest (λ _ _ → note comparison-degree rest)
  degree-conflict _ = []

  read-manner : ∀ {k g} → Grammar → VP k g → FinishVP k → Next
  read-manner read v more [] = []
  read-manner {referential} read v more rest =
    degree-conflict rest ++
    choose adverbs adverb-higher rest (λ a → more (degree-manner v a adverb-comparative)) ++
    choose adverbs adverb-highest rest (λ a → more (degree-manner v a adverb-superlative)) ++
    concatMap (λ c → choose adverbs (adverb-start c) rest (λ a tail →
      with-standard read (head v) c tail (λ y → more (degree-manner v a (adverb-standard c y))))) comparisons
  read-manner _ _ _ _ = []

  -- Consume the numeral once. Its number controls the inflection of
  -- the following unit, whose dimension comes from its syntactic site.
  read-unit : (d : Dimension) → Numeral → List String → (Measure d → Next) → List Result
  read-unit d n ws done = note (measure-unit d (numeral-number n)) ws ++
    choose (units d) (unit-form n) ws (λ u → done (measure n u)) ++
    choose (units d) (λ u → rank-noun (other (numeral-number n)) (unitN u)) ws
      (λ _ _ → note (measure-number d (numeral-number n)) ws)
    where
    other : Number → Number
    other singular = plural
    other plural = singular

  span-adjunct : ∀ {k g} → VP k g → FinishVP k → SpanForm → Next
  span-adjunct v more p input = choose numerals numeral-form input λ n rest →
    read-unit temporal n rest (λ m → more (lasting v p m)) ++ path v more n rest
    where
    path : ∀ {k g} → VP k g → FinishVP k → Numeral → Next
    path (unary u) next n rest with covers-distance u in ok
    ... | true = read-unit spatial n rest (λ m → next (over-distance u ok p m))
    ... | false = []
    path _ _ _ _ = []

  intervals : ∀ {k g} → VP k g → FinishVP k → Next
  intervals v more [] = []
  intervals v more ("for" ∷ rest) = span-adjunct v more for-span rest
  intervals v more input@("every" ∷ rest) = note every-interval rest ++
    choose (units temporal) interval-form input (λ u → more (recurring v u))
  intervals v more input = span-adjunct v more bare-span input

  -- Prefer the local comparison set after a superlative complement.
  -- This avoids generating the same surface form as a VP place adjunct.
  place : ∀ {k g} → VP k g → FinishVP k → Next
  place (copular-np (ranked _ _ _ contextual)) _ _ = []
  place (graded (highest contextual) _) _ _ = []
  place v more rest = consume ("in" ∷ "this" ∷ "class" ∷ []) rest (more (in-class v))

  -- Offer the unmodified VP first. Each further modifier consumes at
  -- least one word. Its NP is parsed by the smaller grammar.
  modifiers : ∀ {k} → Grammar → Nat → FinishVP k → FinishVP k
  modifiers read zero next v rest = next v rest
  modifiers read (suc n) next v rest =
    next v rest ++ intervals v more rest ++
    choose place-words place-word rest (λ p → more (situated v p)) ++
    choose time-words time-word rest (λ w → more (timed v w)) ++
    choose adverbs adverb-form rest (λ a → more (manner v a)) ++
    read-manner read v more rest ++ place v more rest ++
    consume ("first" ∷ []) rest (more (first-place v)) ++
    consume ("with" ∷ []) rest (λ tail → object read tail (λ y → more (with-instrument v y)))
    where more = modifiers read n next

  attach : ∀ {k} → Grammar → FinishVP k → FinishVP k
  attach read next v rest = modifiers read (length rest) next v rest

  -- Expletives can occupy subject and raised-object positions.
  argument : Grammar → Case → (String → String) → List String → (∀ {k} → NP k → Next) → List Result
  argument read c start input next =
    np read c start input next ++
    consume (tokens (spell it)) input (next it) ++
    consume (tokens (spell anticipatory-it)) input (next anticipatory-it) ++
    consume (tokens (spell there)) input (next there)
    where
    spell : ∀ {k} → NP k → String
    spell x = start (np-form c x)

  heads : List Head
  heads = lexical ∷ linking ∷ passive-head ∷ []

  nonfinite : Grammar → Concord → Nonfinite → (k : SubjectKind) → List String → FinishVP k → List Result
  nonfinite read b form k input next = concatMap match heads
    where
    match : Head → List Result
    match h with nonfinite-group form h
    ... | group words f = consume words input λ tail →
      vp read k present b h f tail next

  after-to : Grammar → Concord → (k : SubjectKind) → List String → (Aspect → FinishVP k) → List Result
  after-to read b k rest next =
    concatMap (λ a → nonfinite read b (infinitive a) k rest (next a)) aspects

  -- At sentence start undo only the capitalization the generator
  -- applied to the first verb. Keep all following tokens intact.
  nonfinite-start : (String → String) → List String → Next → List Result
  nonfinite-start start [] next = []
  nonfinite-start start (w ∷ ws) next with primStringEquality (start (lower w)) w
  ... | false = []
  ... | true = next (lower w ∷ ws)

  -- The same markers occur on either side of the matrix clause.
  -- Only plain to passes an open dependency back to the caller.
  FinishPurpose : Set
  FinishPurpose = ∀ {g} → PurposeMarker g → Aspect → VP referential g → Next

  read-purpose : Grammar → Concord → (String → String) → List String → FinishPurpose → List Result
  read-purpose read b start input next =
    consume (start "to" ∷ []) input (λ ws →
      after-to read b referential ws (λ a → next short-purpose a)) ++
    choose purpose-intros (λ p → start (purpose-intro p)) input extended
    where
    consume-marked : PurposeMarker closed → Next
    consume-marked m ws = consume (to-words (purpose-to m)) ws λ rest →
      after-to read b referential rest (λ a → closed-only (next m a))

    extended : PurposeIntro → Next
    extended p ws = note (purpose-link p) ws ++ consume ("not" ∷ []) ws (note negative-to) ++
      consume-marked (extended-purpose p positive) ws ++ consume-marked (extended-purpose p negative) ws

  marked-to : Grammar → Concord → (String → String) → (k : SubjectKind) →
              List String → (ToForm → FinishVP k) → List Result
  marked-to read b start k input next = nonfinite-start start input λ ws →
    concatMap (λ m → consume (to-words m) ws (λ rest →
      after-to read b k rest (λ a → next (to-form m a)))) (plain-to ∷ not-to ∷ to-not ∷ [])

  to-vp : Grammar → Concord → (k : SubjectKind) → List String → (ToForm → FinishVP k) → List Result
  to-vp read b k input next = note infinitive-to input ++
    consume ("not" ∷ []) input (note negative-to) ++ marked-to read b medial k input next

  ing-chain : ∀ {k} → Grammar → Concord → List String → (IngAspect → FinishVP k) → List Result
  ing-chain {k} read b input next = concatMap (λ a → nonfinite read b (ing-form a) k
    input (next a)) (simple-ing ∷ perfect-ing ∷ [])

  ing-vp : Grammar → (String → String) → Concord → List String →
           (IngForm → FinishVP referential) → List Result
  ing-vp read start b input next = nonfinite-start start input λ rest →
    ing-chain read b rest (λ a → next (ing-infl positive a)) ++
    consume ("not" ∷ []) rest (λ tail → ing-chain read b tail (λ a → next (ing-infl negative a)))

  overt-ing : Grammar → (String → String) → List String →
             (IngActor → IngForm → VP referential closed → Next) → List Result
  overt-ing read start input next =
    choose personal-refs (λ p → start (possessive-form p)) input (λ p → finish (genitive p)) ++
    choose personal-refs (λ p → start (np-form accusative (personal-np p))) input (λ p → finish (objective p))
    where
    finish : IngActor → Next
    finish s rest = ing-vp read medial (ing-concord s) rest (λ a → closed-only (next s a))

  nominal-ing : Grammar → (String → String) → Concord → List String → (Gerund → Next) → List Result
  nominal-ing read start b input next =
    ing-vp read start b input (λ a → closed-only (λ v → next (implicit-ing a v))) ++
    overt-ing read start input (λ s a v → next (overt-ing-clause s a v))

  -- The first word may be To, Not or For. The
  -- subject after for has objective case regardless of the outer role.
  to-phrase : Grammar → Concord → (String → String) → List String →
              (∀ {k} → InfinitiveSubject k → ToForm → FinishVP k) → List Result
  to-phrase read b start input next =
    marked-to read b start referential input (next implicit-subject) ++
    consume (start "for" ∷ []) input (λ rest → note object-np rest ++
      argument read accusative medial rest λ x tail →
        to-vp read (subject-concord x) _ tail (next (for-subject x)))

  nominal-to : Grammar → (String → String) → List String → (ToClause → Next) → List Result
  nominal-to read start input next = to-phrase read generic start input
    (λ s a → closed-only (λ v → next (nominal-infinitive s a v)))

  modifier-to : Grammar → Concord → List String → (ToModifier → Next) → List Result
  modifier-to read b input next =
    marked-to read b medial referential input
      (λ a → closed-only (λ v → next (subject-modifier a v))) ++
    to-phrase read generic medial input
      (λ s a → open-only (λ e v → next (object-modifier e s a v)))

  event-subject : Grammar → (String → String) → List String → (NP eventive → Next) → List Result
  event-subject read start input next =
    nominal-to read start input (λ c → next (to-subject c)) ++
    nominal-ing read start generic input (λ g → next (ing-subject g)) ++
    choose personal-refs (λ p → start (possessive-form p)) input
      (λ p rest → choose activity-nouns activity-form rest (λ n → next (activity-name p n)))

  subject : Grammar → (String → String) → List String → (∀ {k} → NP k → Next) → List Result
  subject read start input next =
    argument read nominative start input next ++
    event-subject read start input next

  -- Separate the finite predicate from the decision to pronounce a subject.
  finite-at : ∀ {k} → List Reduction → Grammar → (Inflection → Head → Agreement → Layout) → Concord →
              List String → List String → Inflection → FinishVP k → List Result
  finite-at {k} choices read order a front rest i next = concatMap match heads
    where
    -- Preserve the point between ought (not) and the required to,
    -- including across an inverted subject and a contracted negative.
    match-tail : List String → List String → Next → List Result
    match-tail [] input done = done input
    match-tail ("to" ∷ ws) input done = note infinitive-to input ++ consume ("to" ∷ ws) input done
    match-tail (w ∷ ws) input done = consume (w ∷ []) input (λ tail → match-tail ws tail done)

    check : Head → Layout → List Result
    check h (layout before after f) = consume before front λ where
      [] → match-tail after rest λ tail →
        vp read k (Inflection.tense i) a h f tail next
      (_ ∷ _) → []

    match : Head → List Result
    match h = concatMap (check h) (variants choices (order i h (verb-agr a)))

  finite-with : ∀ {k} → License → Grammar → (Inflection → Head → Agreement → Layout) → Concord →
                List String → List String → (Inflection → FinishVP k) → List Result
  finite-with allow read order a front rest next = search (at-verb front rest)
    where
    search : List Reduction → List Result
    search choices = concatMap (λ i → finite-at choices read order a front rest i (next i))
      (inflections allow (leads choices front rest))

  finite-vp : ∀ {k} → Grammar → (Inflection → Head → Agreement → Layout) → Concord →
              List String → List String → (Inflection → FinishVP k) → List Result
  finite-vp read order a [] = finite-with (licensed declarative) read order a []
  finite-vp read order a front@(_ ∷ _) = finite-with (licensed interrogative) read order a front

  -- The overt subject controls an inverted auxiliary. For a contracted
  -- negative keep the checkpoint on the first word of the subject.
  finite-subject : Grammar → List String → (String → String) → List String →
                   (∀ {k} → NP k → Next) → List Result
  finite-subject read front start input next =
    subject read start input (λ x tail → next x tail ++ agreement-note (agreement x) tail) ++
    note subject-np input
    where
    agreement-note : Agreement → Next
    agreement-note a tail with at-verb front [] | front-agrees front a
    ... | _ ∷ _ | _ = note (negative-agreement a) input
    ... | [] | false = note (inverted-agreement a) tail
    ... | [] | true = []

  finite-clause : Grammar → Mood → List String → (String → String) →
                  List String → FinishClause → List Result
  finite-clause read m front start input next with can-invert front
  ... | false = []
  ... | true = finite-subject read front start input (λ x rest →
      finite-vp read (verb-layout m) (subject-concord x) front rest (next x))

  -- A degree question inverts only when it is a direct question.
  -- An exclamation or an embedded question keeps subject-first order.
  degree-body : Grammar → Mood → (p : FrontDegree) → List String → (DegreeBody p → Next) → List Result
  degree-body read m p input next = note (degree-order m) input ++ ordered m input
    where
    copula : List String → NP referential → List String → (Tense → Next) → List Result
    copula [] x ws done = note (finite-verb (agreement x)) ws ++
      choose (present ∷ past ∷ []) (λ t → be-form t (agreement x) finite) ws done
    copula front x ws done =
      choose (present ∷ past ∷ []) (λ t → be-form t (agreement x) finite) front (λ t _ → done t ws)

    nominal : ∀ {p} → nominal-front p ≡ true → List String → NP referential → List String →
              (DegreeBody p → Next) → List Result
    nominal ok front x ws done =
      copula front x ws (λ t → done (nominal-predicate ok x t)) ++
      finite-vp read (body-layout m) (subject-concord x) front ws λ i → λ where
        {direct-object} v → done (fronted-object ok x i v)
        {_} _ → note required-gap

    site : (d : FrontDegree) → List String → NP referential → List String →
           (DegreeBody d → Next) → List Result
    site (whatArt _ _ _) = nominal refl
    site (howArt _ _) = nominal refl
    site (howAdj _) = λ front x ws done → copula front x ws (λ t → done (adjectival-predicate x t))
    site (howAdv _) = λ front x ws done →
      finite-vp read (body-layout m) (subject-concord x) front ws
        (λ i → closed-only (λ v → done (fronted-manner x i v)))
    site (howeverArt _ _) = λ _ _ _ _ → []

    ordered : Mood → Next
    ordered declarative ws = np read nominative medial ws (λ x tail → site p [] x tail next)
    ordered interrogative [] = []
    ordered interrogative (v ∷ ws) =
      np read nominative medial ws (λ x tail → site p (v ∷ []) x tail next)

  how-body : Grammar → Mood → (String → String) → List String →
             ((p : FrontDegree) → how-front p ≡ true → DegreeBody p → Next) → List Result
  how-body read m start input next = consume (start "how" ∷ []) input λ rest →
    note how-degree rest ++ choose (front-candidates "how" rest) (λ p → start (front-degree-form p)) input match
    where
    match : FrontDegree → Next
    match p with how-front p in ok
    ... | true = λ ws → degree-body read m p ws (next p ok)
    ... | false = λ _ → []

  -- A non-subject dependency needs both an overt subject and a gap.
  object-dependency : Grammar → Mood → List String →
    (∀ {k g} → Inflection → NonSubject g → NP k → VP k g → Next) → List Result
  object-dependency read m input next = ordered m input
    where
    overt : List String → Next
    overt front rest = finite-subject read front medial rest λ x tail →
      finite-vp read (body-layout m) (subject-concord x) front tail
        (λ i → open-only (λ e v → next i e x v))

    ordered : Mood → Next
    ordered declarative rest = overt [] rest
    ordered interrogative [] = []
    ordered interrogative (aux ∷ rest) with can-invert (aux ∷ [])
    ... | true = overt (aux ∷ []) rest
    ... | false = []

  -- A subject dependency has no overt NP in the clause and no VP gap.
  dependency : Grammar → Mood → Concord → List String →
               (Inflection → Dependency → Next) → List Result
  dependency read m a input next =
    finite-vp read (body-layout declarative) a [] input
      (λ i → closed-only (λ v → next i (subject-site v))) ++
    object-dependency read m input (λ i e x v → next i (object-site e x v))

  -- One local dependency, as in a restrictive relative. No inversion
  -- and no second overt object to fill the same argument position.
  ever-dependency : Grammar → EverMarker → (String → String) → List String →
                    (WhPhrase → Inflection → Dependency → Next) → List Result
  ever-dependency read m start input done = consume (prefix-words m) input markers
    where
    prefix-words : EverMarker → List String
    prefix-words suffix-ever = []
    prefix-words no-matter = start "no" ∷ "matter" ∷ []

    markers : Next
    markers [] = []
    markers (lead ∷ rest) =
      consume (tokens (start (ever-word m "which"))) input (note ever-noun) ++
      choose (ever-heads m (lower lead) rest) (λ w → start (ever-form m w)) input
        (λ w tail → note ever-site tail ++ dependency read declarative (wh-concord w) tail (done w))

  -- The spelling function supplied by the NP caller decides whether
  -- capitalization is needed, including inside questions and complements.
  free-np : Grammar → (NP referential → String) → List String → FinishNP → List Result
  free-np read spell [] next = []
  free-np read spell ("no" ∷ "matter" ∷ rest) next = note no-matter-np rest
  free-np read spell (lead ∷ rest) next =
    ever-dependency read suffix-ever medial (lower lead ∷ rest) λ w i d → check (free-relative w i d)
    where
    -- Only the first word was lowercased. The dependency reader has
    -- already checked the rest, including any unexpanded contractions.
    check : FinishNP
    check x tail with tokens (spell x)
    ... | [] = []
    ... | w ∷ _ = consume (w ∷ []) (lead ∷ []) (λ _ → next x tail)

  FinishCircumstance : Set
  FinishCircumstance = ∀ {k} → EverMarker → Circumstance → NP k → Inflection → VP k closed → Next

  read-circumstance : Grammar → EverMarker → (String → String) → List String →
                      FinishCircumstance → List Result
  read-circumstance read m start input next =
    choose (timeAdv ∷ placeAdv ∷ wayAdv ∷ []) (λ c → start (circumstance-form m c)) input λ c rest →
      finite-clause read declarative [] medial rest (λ x i → closed-only (next m c x i))

  read-ever : Grammar → (String → String) → List String →
              (EverMarker → EverClause → Next) → List Result
  read-ever read start input next = concatMap try (suffix-ever ∷ no-matter ∷ [])
    where
    try : EverMarker → List Result
    try m =
      ever-dependency read m start input (λ w i d → next m (nominal-ever w i d)) ++
      read-circumstance read m start input (λ _ c x i v → next m (adverbial-ever c x i v)) ++
      consume (tokens (start (ever-word m "how"))) input (λ rest →
        how-body read declarative medial ("how" ∷ rest) (λ p ok b → next m (degree-ever p ok b)))

  -- Only the bare passive omits be. The -ing chain covers both
  -- "reading a book" and "being read by Mary", including perfects.
  reduced-part : ∀ {k} → Grammar → Concord → List String → (Participle k → Next) → List Result
  reduced-part {referential} read b input next =
    vp read referential present b passive-head participle input (closed-only reduced)
    where
    reduced : VP referential closed → Next
    reduced v with head v in eq
    ... | passive-head = next (past-part v eq)
    ... | _ = λ _ → []
  reduced-part _ _ _ _ = []

  read-participle : ∀ {k} → Grammar → (String → String) → Concord → List String →
                    (Participle k → Next) → List Result
  read-participle read start b input next = nonfinite-start start input λ rest →
    ing-chain read b rest (λ a → closed-only (λ v → next (ing-part a v))) ++
    reduced-part read b rest next

  signed-part : ∀ {k} → Grammar → (String → String) → NP k → List String →
                (Polarity → Participle k → Next) → List Result
  signed-part read start x input next = note participle-start input ++
    read-participle read start (subject-concord x) input (next positive) ++
    consume (start "not" ∷ []) input (λ rest → note participle-start rest ++
      read-participle read medial (subject-concord x) rest (next negative))

  read-shared : ∀ {k} → Grammar → (String → String) → NP k → List String →
                (ParticipialClause k → Next) → List Result
  read-shared {referential} read start x input next =
    signed-part read start x input (λ pol p → next (shared-part pol p))
  read-shared _ _ _ _ _ = []

  read-supplement : ∀ {k} → Grammar → (String → String) → NP k → List String →
                    (ParticipialClause k → Next) → List Result
  read-supplement read start x input next =
    read-shared read start x input next ++
    argument read nominative start input (λ y tail →
      signed-part read medial y tail (λ pol p → next (absolute-part y pol p)))

  -- A phrase such as "as old a book as this one" pairs the two
  -- occurrences of as. Parse the standard with the smaller NP grammar.
  read-article : Grammar → String → List String → (NP referential → List Result) → List Result
  read-article read lead rest match = start lead
    where
    finish : ArticleDegree ⊤ → Noun count → Next
    finish (soArt a) n _ = match (article-noun (soArt a) n)
    finish (tooArt a) n _ = match (article-noun (tooArt a) n)
    finish (asArt a _) n ws = note standard-as ws ++ consume ("as" ∷ []) ws
      (λ tail → object read tail (λ y _ → match (article-noun (asArt a y) n)))
    finish (noLessArt _) n ws = note standard-than ws ++ consume ("than" ∷ []) ws
      (λ tail → object read tail (λ y _ → match (article-noun (noLessArt y) n)))

    body : ArticleDegree ⊤ → Next
    -- Bare "as + adjective" can instead be a predicative complement
    -- or the start of an equative. Do not mask that diagnostic.
    body d@(asArt _ _) ws = choose (nouns count) article-body ws (finish d)
    body d ws = note degree-article ws ++ choose (nouns count) article-body ws (finish d)

    start : String → List Result
    start "so" = note degree-article rest ++ choose adjectives adjective-form rest (λ a → body (soArt a))
    start "too" = choose adjectives adjective-form rest (λ a → body (tooArt a))
    start "as" = choose adjectives adjective-form rest (λ a → body (asArt a tt))
    start "no" = consume ("less" ∷ []) rest (body (noLessArt tt))
    start _ = []

  -- A final appositive ends with the phrase or sentence. Medially the
  -- closing comma can double as the boundary of a following clause.
  close-supplement : Expectation → Next → Next
  close-supplement e next [] = next []
  close-supplement e next ws@("," ∷ w ∷ rest) = next (w ∷ rest) ++ next ws
  close-supplement e next ws@("." ∷ _) = next ws
  close-supplement e next ws@("?" ∷ _) = next ws
  close-supplement e next ws@("!" ∷ _) = next ws
  close-supplement e next ws = note e ws

  appositions : NP referential → FinishNP → Next
  appositions (fixed f) next ("," ∷ rest) with fixed-class f in ok
  ... | nonpersonal = []
  ... | personal = choose (nominal-candidates rest) (np-head accusative) rest pair-with
    where
    pair-with : FinishNP
    pair-with (possessed p n) = close-supplement apposition-comma (next (apposed f ok (by-relation added-description p n)))
    pair-with (common aD m n) = close-supplement apposition-comma (next (apposed f ok (by-class m n)))
    pair-with _ = λ _ → []
  appositions (possessed p n) next rest = names identifying rest ++ consume ("," ∷ []) rest (names added-name)
    where
    pair-with : Naming → FinishNP
    pair-with a (fixed f) ws with fixed-class f in ok
    ... | nonpersonal = []
    ... | personal = finish a (next (apposed f ok (by-relation a p n))) ws
      where
      finish : Naming → Next → Next
      finish identifying done = done
      finish _ done = close-supplement apposition-comma done
    pair-with a _ _ = []

    names : Naming → Next
    names a ws = choose atomic-nominals (np-head nominative) ws (pair-with a)
  appositions _ _ _ = []

  -- A complete finite clause can supply content only for a noun
  -- admitting that marker. The relative search below still runs.
  noun-content : ∀ {c j} → Grammar → Determiner c j → Modifier → (n : Noun c) →
                 List String → FinishNP → List Result
  noun-content read d a n rest next = try thatC ++ try zeroC
    where
    try : DeclarativeMarker → List Result
    try m with licenses-content n m in ok
    ... | false = []
    ... | true = consume (declarative-prefix m) rest λ tail →
      finite-clause read declarative [] medial tail λ y i →
        closed-only (λ v → next (with-content d a n (noun-clause m ok y i v)))

  FinishRelative : RelativeUse → HeadClass → Set
  FinishRelative u h = Inflection → RelativeClause u h → Next

  -- Match the inflected chain when C is missing from be or a selected
  -- preposition has moved with its object. Reuse the ordinary affirmative,
  -- negative and contracted layouts, including the selected verb form.
  site-chain : Mood → List String → Head → Agreement → List String → (Inflection → VerbForm → Next) → List Result
  site-chain m front h a ws done = concatMap try (inflections (licensed m) (leads choices front ws))
    where
    choices = at-verb front ws
    try : Inflection → List Result
    try i = concatMap match (variants choices (body-layout m i h a))
      where
      match : Layout → List Result
      match (layout before after f) = consume before front λ where
        [] → consume after ws (done i f)
        (_ ∷ _) → []

  -- Direct questions invert the first finite word after the wh phrase.
  -- An embedded question has its own subject and declarative word order.
  adverb-body : Grammar → Mood → (String → String) → List String →
                (Inflection → AdverbBody → Next) → List Result
  adverb-body read m start input done =
    choose question-adverbs (λ q → start (question-adverb q)) input (ordered m)
    where
    adjunct : ∀ {k} → QuestionAdverb → NP k → Inflection → VP k closed → Next
    adjunct q x i v with adverb-allowed q v in ok
    ... | true = done i (adverb-site q x v ok)
    ... | false = note (adverb-conflict q)

    predicate-site : ∀ {k} → QuestionAdverb → List String → NP k → Next
    predicate-site {referential} q front x ws with predicative-adverb q in ok
    ... | true = site-chain m front linking (agreement x) ws (λ i _ → done i (be-site q ok x))
    ... | false = []
    predicate-site _ _ _ _ = []

    after-subject : ∀ {k} → QuestionAdverb → List String → NP k → Next
    after-subject q front x tail with front-agrees front (agreement x)
    ... | false = note (adverb-agreement (agreement x)) tail
    ... | true = finite-vp read (body-layout m) (subject-concord x) front tail
      (λ i → closed-only (adjunct q x i)) ++ predicate-site q front x tail

    ordered : Mood → QuestionAdverb → Next
    ordered declarative q rest = note embedded-order rest ++ subject read medial rest (after-subject q [])
    ordered interrogative q [] = note adverb-order []
    ordered interrogative q (aux ∷ rest) with can-invert (aux ∷ [])
    ... | false = note adverb-order (aux ∷ rest)
    ... | true = note subject-np rest ++ subject read medial rest (after-subject q (aux ∷ []))

  missing-predicate : ∀ {h k} → DeclarativeMarker → FinishRelative restrictive h → NP k → Next
  missing-predicate {k = referential} m done y ws =
    site-chain declarative [] linking (agreement y) ws (λ i _ → done i (predicative m y))
  missing-predicate _ _ _ _ = []

  -- Share the preposition, optional "the roof of" path and lexical
  -- stem between interrogatives and relatives. Only the NP differs.
  prep-path : (String → String) → List String → (PrepVerb → PrepPath → Next) → List Result
  prep-path start ws site = choose prep-verbs (λ v → start (prep-word v)) ws path
    where
    path : PrepVerb → Next
    path v rest = site v simple-path rest ++ consume ("the" ∷ []) rest (λ tail →
      choose (nouns count) (rank-noun singular) tail λ n body →
        consume ("of" ∷ []) body (site v (via-noun n)))

  fronted-head : Grammar → Mood → List String →
                 (NP referential → Inflection → VerbForm → Next) → List Result
  fronted-head read m input stem = ordered m input
    where
    overt : List String → Next
    overt front ws = np read nominative medial ws λ x tail →
      site-chain m front lexical (agreement x) tail (stem x)

    ordered : Mood → Next
    ordered declarative ws = overt [] ws
    ordered interrogative [] = note pp-order []
    ordered interrogative (aux ∷ ws) with can-invert (aux ∷ [])
    ... | false = note pp-order (aux ∷ ws)
    ... | true = note subject-np ws ++ overt (aux ∷ []) ws

  fronted-verb : Grammar → Mood → PrepVerb → List String →
                 (NP referential → Inflection → Next) → List Result
  fronted-verb read m v input done = fronted-head read m input λ x i f ws →
    note (prep-selection v) ws ++
    consume (prep-stem (Inflection.tense i) (agreement x) f v ∷ []) ws λ rest →
      consume (prep-word v ∷ []) rest (λ _ → note repeated-prep rest) ++ done x i rest

  -- "On" can also be a preposition. Diagnose particle fronting only
  -- after recognizing the corresponding inflected verb in the clause.
  check-particle : Grammar → Mood → ParticleVerb → Next
  check-particle read m v input = fronted-head read m input λ x i f ws →
    consume (particle-stem (Inflection.tense i) (agreement x) f v ∷ []) ws
      (λ _ → note (fronted-particle v) ws)

  fronted-relative : ∀ {u} → Grammar → (h : HeadClass) → FinishRelative u h → Next
  fronted-relative read h done ws =
    prep-path medial ws (λ v p rest →
      note (pp-marker h) rest ++ consume (prep-relative h ∷ []) rest λ tail →
        fronted-verb read declarative v tail (λ y i → done i (fronted-pp h v p y))) ++
    choose particle-verbs particle-word ws (λ v rest →
      consume (prep-relative h ∷ []) rest (check-particle read declarative v))

  read-whose : (String → String) → List String →
               (Number → Modifier → Noun count → Next) → List Result
  read-whose start input next = consume (start "whose" ∷ []) input λ rest →
    note whose-head rest ++ nouns-at singular rest ++ nouns-at plural rest
    where
    nouns-at : Number → Next
    nouns-at n rest = choose (nominal-bodies {count} _,_ rest)
      (λ { (m , x) → start (wh-nominal-form (whose n m x)) }) input
      (λ { (m , x) → next n m x })

  -- Look ahead at the determiner before generating nominal heads.
  -- In an initial PP the pronoun is spelled whom, never who.
  read-wh-nominal : (String → String) → (WhNominal → String) → List String →
                    (WhNominal → Next) → List Result
  read-wh-nominal start spell input next =
    choose (simple-wh who ∷ simple-wh what ∷ []) (λ w → start (spell w)) input next ++
    consume (start "which" ∷ []) input (λ rest → choose
      (nominal-bodies (which singular) rest ++ nominal-bodies (which plural) rest)
      (λ w → start (wh-form w)) input (λ w → next (simple-wh w))) ++
    read-whose start input (λ n m x → next (whose n m x)) ++
    read-amount count ++ read-amount mass
    where
    read-amount : Countability → List Result
    read-amount c = consume (tokens (start (amount-question-form c))) input λ rest →
      note (amount-head c) rest ++ choose adjectives adjective-form rest (λ _ → note (amount-head c)) ++
      choose (nominal-bodies {c} _,_ rest) (λ { (m , x) → amount-body m x }) rest
        (λ { (m , x) → next (amount-wh m x) })

  wh-body : Grammar → Mood → (String → String) → List String →
            (Inflection → WhBody → Next) → List Result
  wh-body read m start input done =
    read-wh-nominal start wh-nominal-form input (λ w rest →
      nominal-note m w rest ++ dependency read m (wh-nominal-concord w) rest (λ i d → done i (wh-site w d))) ++
    consume (start "whom" ∷ []) input (λ ws → whom-note m ws ++
      object-dependency read m ws (λ i e x v → done i (whom-site e x v))) ++
    prep-path start input (λ v p rest → note prep-question-np rest ++
      read-wh-nominal medial prep-wh-form rest λ w tail →
        order-note m tail ++ fronted-verb read m v tail (λ x i → done i (pp-site v p w x))) ++
    choose particle-verbs (λ v → start (particle-word v)) input (λ v rest →
      read-wh-nominal medial prep-wh-form rest (λ _ → check-particle read m v))
    where
    order-note : Mood → Next
    order-note declarative = note embedded-order
    order-note interrogative _ = []

    -- On the subject reading, an auxiliary must agree with the whole
    -- phrase. An overt subject on the object reading can take us further.
    subject-note : Agreement → Next
    subject-note a [] = []
    subject-note a (aux ∷ tail) with can-invert (aux ∷ []) | front-agrees (aux ∷ []) a
    ... | true | false = note (check-wh-subject a) tail
    ... | _ | _ = []

    nominal-note : Mood → WhNominal → Next
    nominal-note interrogative w@(amount-wh {c} _ _) = λ rest →
      note (amount-order c) rest ++ subject-note (verb-agr (wh-nominal-concord w)) rest
    nominal-note mood _ = order-note mood

    whom-note : Mood → Next
    whom-note declarative ws@(aux ∷ _) with can-invert (aux ∷ [])
    ... | true = note embedded-order ws
    ... | false = note whom-subject ws
    whom-note _ ws = note whom-subject ws

  -- Both uses admit objective whom, possessive whose and fronted PPs.
  shared-relative : ∀ {u} → Grammar → (h : HeadClass) → FinishRelative u h → Next
  shared-relative read h done input =
    special h done input ++ fronted-relative read h done input ++
    read-whose medial input (λ n m x rest →
      dependency read declarative (wh-nominal-concord (whose n m x)) rest
        (λ i d → done i (whose-relative n m x d)))
    where
    special : ∀ {u} → (h : HeadClass) → FinishRelative u h → Next
    special personal done ("whom" ∷ ws) =
      note whom-subject ws ++ object-dependency read declarative ws
        (λ i e y v → done i (objective-whom e y v))
    special personal done _ = []
    special nonpersonal done ws = choose (whereR ∷ whenR ∷ []) relative-adverb ws λ r tail →
      finite-clause read declarative [] medial tail
        (λ y i → closed-only (λ v → done i (adverb-relative r y v)))

  read-aside : ∀ {h} → Grammar → Antecedent (NP referential) supplementary h → FinishNP → Next
  read-aside {h} read a next ("," ∷ ws) =
    note (aside-marker h) ws ++ shared-relative read h done ws ++
    consume (supplement-marker h ∷ []) ws (λ tail →
      dependency read declarative (antecedent-concord a) tail (λ i d → done i (nonrestrictive h d)))
    where
    done : FinishRelative supplementary h
    done i r = close-supplement relative-comma (next (relative-np supplementary a i r))
  read-aside _ _ _ _ = []

  read-restriction : ∀ {c h} → Grammar → Noun c → Antecedent (NP referential) restrictive h →
                     FinishNP → Next
  read-restriction {h = h} read n a next ws =
    choose (relativizers h) relative-form ws
      (λ r tail → dependency read declarative (antecedent-concord a) tail
        (λ i dep → done i (marked r dep))) ++
    shared-relative read h done ws ++
    consume ("that" ∷ []) ws (λ tail → np read nominative medial tail (missing-predicate thatC done)) ++
    argument read nominative medial ws (λ y tail →
      missing-predicate zeroC done y tail ++
      finite-vp read (body-layout declarative) (subject-concord y) [] tail (contact-site y))
    where
    done : FinishRelative restrictive h
    done i r = next (relative-np restrictive a i r)

    contact-site : ∀ {k} → NP k → Inflection → FinishVP k
    contact-site y i {closed} v with licenses-content n thatC | licenses-content n zeroC
    ... | true | false = note content-that
    ... | _ | _ = note required-gap
    contact-site y i v = open-only (λ e w → done i (contact e y w)) v

  -- Pass on the unmodified NP as well. In particular, a following
  -- with-phrase may belong to the VP instead.
  single-np : Grammar → (NP referential → String) → List String → FinishNP → List Result
  single-np read spell [] next = []
  single-np read spell input@(lead ∷ rest) next =
    concatMap match (nominal-candidates input) ++ concatMap match (pre-nominals input) ++
    read-article read (lower lead) rest match ++ free-np read spell input next
    where
    marker-check : HeadClass → Next
    marker-check personal rest@("which" ∷ _) = note (relative-marker personal) rest
    marker-check nonpersonal rest@("who" ∷ _) = note (relative-marker nonpersonal) rest
    marker-check _ _ = []

    extend : FinishNP
    extend x@(common d m n) rest@(_ ∷ _) =
      marker-check (head-class n) rest ++ next x rest ++
      noun-content read d m n rest next ++
      read-restriction read n (common-head d m n) next rest ++
      read-aside read (common-head d m n) next rest ++
      modifier-to read (subject-concord x) rest (λ r → next (to-modified d m n r)) ++
      read-participle read medial (subject-concord x) rest (λ p → next (post-modified d m n p)) ++
      consume ("with" ∷ []) rest (λ tail → object read tail (λ y → next (with-noun d m n y))) ++
      -- A relative may already be inside y. Also offer attachment to
      -- the larger phrase, taking agreement from n rather than y.
      consume ("of" ∷ []) rest (λ tail → object read tail λ y ws →
        next (of-noun d m n y) ws ++
        read-restriction read n (of-head d m n y) next ws ++
        read-aside read (of-head d m n y) next ws)
    extend x@(fixed f) rest = next x rest ++ appositions x next rest ++ read-aside read (name-head f) next rest
    extend x rest = next x rest ++ appositions x next rest

    -- A matched article or modifier is useful even if no entire NP
    -- matches. Do not treat the first word alone as a complete NP.
    expected-noun : NP referential → Expectation
    expected-noun (amount-noun _ _ _) = quantity-number-error
    expected-noun (ranked one-of _ _ _) = rank-number
    expected-noun (common enoughPlural _ _) = enough-position
    expected-noun (common enoughMass _ _) = enough-position
    expected-noun (common (suchD _) _ _) = such-article
    expected-noun _ = noun-tail

    tail-np : NP referential → List String → Next
    tail-np x [] rest = extend x rest
    tail-np x (w ∷ ws) rest = note (expected-noun x) rest ++ consume (w ∷ []) rest (tail-np x ws)

    match : NP referential → List Result
    match x with tokens (spell x)
    ... | [] = []
    ... | w ∷ ws = consume (w ∷ []) input (tail-np x ws)

  -- Check case only for pronouns whose forms differ.
  pronoun-case : Case → Case → (String → String) → Next → Next
  pronoun-case given wanted start warn input =
    choose atomic-nominals (λ x → start (np-form given x)) input check
    where
    check : NP referential → Next
    check (pro p) tail with primStringEquality (np-form given (pro p)) (np-form wanted (pro p))
    ... | false = warn tail
    ... | true = []
    check _ _ = []

  -- Keep the shorter NP for clause coordination. A nominal and joins
  -- two phrases in the same case, but only the left can be initial.
  read-np : Grammar → Case → (String → String) → List String → FinishNP → List Result
  read-np read c start input next =
    single-np read (λ x → start (np-form c x)) input finish ++ first-case input
    where
    wrong-case : Case → (String → String) → Next
    wrong-case nominative f = pronoun-case accusative nominative f (note (conjunct-case nominative))
    wrong-case accusative f = pronoun-case nominative accusative f (note (conjunct-case accusative))

    finish : FinishNP
    finish x rest = next x rest ++ consume (connector-form (coordinate andC) ∷ []) rest λ tail →
      note (conjunct-np c) tail ++ wrong-case c medial tail ++
      np read c medial tail (λ y → next (and-np x y))

    first-case : Next
    first-case ws@(_ ∷ "and" ∷ _) = wrong-case c start ws
    first-case _ = []

  read-agent : Grammar → List String → (PassiveAgent → Next) → List Result
  read-agent read input next = next implicit-agent input ++
    consume ("by" ∷ []) input (λ tail → object read tail (λ y → next (by-agent y)))

  event-forms : (r : EventVerb) → (EventForm r → List Result) → List Result
  event-forms r next with takes-parts (eventFrame r) in eq
  ... | false = next whole
  ... | true = next whole ++ next (ongoing eq)

  -- A reduced passive has an internal patient and no free object.
  read-result : ∀ {k} → Grammar → EventVerb → NP k → List String → FinishVP referential → List Result
  read-result {referential} read r y input next with takes-parts (eventFrame r) in eq
  ... | false = []
  ... | true = choose binaries (binary-form present (agreement y) participle) input
    (λ v rest → read-agent read rest (λ a → next (result-object r eq y v a)))
  read-result _ _ _ _ _ = []

  -- Both passive constructions inherit the lower subject requirement.
  raised-passive : Grammar → ReadVP
  raised-passive read k t b passive-head f input next =
    choose object-raisers (object-raiser-form t (verb-agr b) f) input
      (λ r rest → read-agent read rest (λ y tail →
        to-vp read b k tail (λ a v → next (ecm-passive-to r y a v)))) ++
    choose event-verbs (event-form t (verb-agr b) f) input passive-complement
    where
    passive-complement : EventVerb → Next
    passive-complement r rest with passivizes (eventFrame r) in eq
    ... | false = []
    ... | true = read-agent read rest λ y tail →
      note (passive-start r) tail ++ event-forms r λ a →
        consume (passive-prefix a) tail λ ws →
          nonfinite read b (event-complement a) k ws (λ v → next (passive-event r eq y a v))
  raised-passive _ _ _ _ _ _ _ _ = []

  -- A nominative can introduce a finite complement of believe unless followed by to.
  ecm-pronoun : Next
  ecm-pronoun = pronoun-case nominative accusative medial λ where
    tail@("to" ∷ _) → note ecm-case tail
    _ → []

  finite-pronoun : DeclarativeMarker → Next
  finite-pronoun thatC = pronoun-case accusative nominative medial (note finite-case)
  finite-pronoun zeroC _ = []

  declarative-complement : Grammar → List String → (DeclarativeMarker → FinishClause) → List Result
  declarative-complement read input next =
    concatMap (λ m → consume (declarative-prefix m) input λ tail →
      finite-pronoun m tail ++ finite-clause read declarative [] medial tail (next m))
      (thatC ∷ zeroC ∷ [])

  -- Unlike a Tough adjective, an extraposing predicate leaves the
  -- lower object position available to the usual clause/wh rules.
  read-delayed : Grammar → Concord → List String → (∀ {g} → Extraposition g → Next) → List Result
  read-delayed read b input next =
    choose clause-adjectives clause-adjective-form input (λ c rest →
      note (infinitival-evaluation c) rest ++
      to-phrase read b medial rest (λ s a v → next (delayed-infinitive c s a v))) ++
    choose finite-adjectives finite-adjective-form input (λ c rest →
      declarative-complement read rest (λ m y i v → next (delayed-that c m y i v)))

  module _ (read : Grammar) (t : Tense) (binder : Concord) (f : VerbForm)
           (next : FinishVP referential) where
    private
      a : Agreement
      a = verb-agr binder

    amount-tail : AmountHead → NP referential → Next
    amount-tail h (amount-noun q m n) rest = consume (quantity-marker q ∷ []) rest
      (λ ws → read-standard read lexical ws (λ y → next (compare-amount h q m n y)))
    amount-tail _ _ _ = []

    -- Absolute degree and comparative difference both attach to
    -- the adjective. Only a comparative can introduce a than-standard.
    scaled : ∀ {d} → Measure d → Next
    scaled {d} m ws = note (measure-adjective d) ws ++ concatMap try (scales d)
      where
      absolute : (s : Scale d) → List Result
      absolute s with absolute-scale s in ok
      ... | true = consume (adjective-form (scale-adjective s) ∷ []) ws (next (extent m s ok))
      ... | false = []

      try : Scale d → List Result
      try s = absolute s ++ consume (tokens (comparative-form (scale-adjective s))) ws (λ rest →
        next (difference m s nothing) rest ++
        with-standard read linking greater rest (λ y → next (difference m s (just y))))

    compare-adjective : Comparison → Next
    compare-adjective c input = choose adjectives (comparison-start c) input
      (λ adj rest → with-standard read linking c rest (standard adj))
      where
      standard : Adjective → Standard (NP referential) → Next
      standard adj (nominal-standard y) = next (compare-to c adj y)
      standard adj (clause-standard y t) = next (compare-clause c adj y t)

    second-object : ∀ {d} → Transfer d → NP referential → Next
    second-object {alternating} v y rest = object read rest (λ z → next (double-object v y z))
    second-object {to-only} _ _ _ = []

    recipient-phrase : Binary → NP referential → Next
    recipient-phrase (transfer v) y rest =
      consume ("to" ∷ []) rest (λ tail → object read tail (λ z → next (to-dative v y z))) ++
      second-object v y rest
    recipient-phrase _ _ _ = []

    control : List SubjectController → Next
    control entries input = choose entries (complement-form t a f) input
      (λ c rest → to-vp read binder referential rest (λ b v → next (control-s-to c b v)))

    -- Keep the wh dependency local. A yes/no complement must already
    -- have all its arguments when the outer VP is built.
    indirect : ComplementPredicate finite-question → Next
    indirect c input =
      adverb-body read declarative medial input (λ i b → next (adverb-clause c i b)) ++
      how-body read declarative medial input (λ p ok b → next (how-clause c p ok b)) ++
      choose polar-markers marker-form input (λ m rest → note embedded-order rest ++
        finite-clause read declarative [] medial rest
          (λ y i → closed-only (λ v → next (polar-clause c m y i v)))) ++
      wh-body read declarative medial input (λ i b → next (wh-complement c i b))

    with-actor : (c : ComplementPredicate gerund) → AllowsOvert c → Next
    with-actor c e rest = note gerund-start rest ++
      overt-ing read medial rest (λ s b v → next (independent-ing c e s b v))

    independent : (c : ComplementPredicate gerund) → Next
    independent enjoyV = with-actor enjoyV enjoy-overt
    independent mindV = with-actor mindV mind-overt
    independent try-ingV _ = []

    event-complement-of : EventVerb → Next
    event-complement-of r rest = note object-np rest ++
      argument read accusative medial rest λ y tail →
        note (event-start r) tail ++
        event-forms r (λ a → nonfinite read (subject-concord y) (event-complement a) _ tail
          (λ v → next (event-object r y a v))) ++
        read-result read r y tail next

    tough-complement : Concord → List String →
      (∀ {k g} → ToughAdjective → NonSubject g → InfinitiveSubject k → ToForm → VP k g → Next) →
      List Result
    tough-complement b input finish = choose tough-adjectives tough-form input
      (λ c rest → note to-or-for rest ++ to-phrase read b medial rest
        (λ s b → open-only (λ e v → finish c e s b v)))

    subject-complement : LinkVerb → Next
    subject-complement v rest = note (link-complement v) rest ++ as-adjective ++ as-nominal
      where
      as-adjective : List Result
      as-adjective with LinkEntry.adjective-use (linkFrame v) in ok
      ... | permitted = choose adjectives adjective-form rest (λ c → next (link-adjective v ok c))
      ... | _ = []

      as-nominal : List Result
      as-nominal with LinkEntry.nominal-use (linkFrame v) in ok
      ... | permitted = object read rest (λ y → next (link-nominal v ok y))
      ... | _ = []

    object-adjective : ObjectPredicator adjective-C → Next
    object-adjective v rest = object read rest λ y tail →
      missing-marker v tail ++ consume (predicator-prefix v) tail λ ws →
        tough-complement (implicit-actor v binder generic) ws
          (λ c e s b w → next (object-tough-to v y c e s b w)) ++
        choose adjectives adjective-form ws (λ c → next (object-predicate v y c))
      where
      missing-marker : ObjectPredicator adjective-C → Next
      missing-marker seeAsV ws = choose adjectives adjective-form ws (λ _ → note missing-as)
      missing-marker findV ("as" ∷ ws) = note unexpected-as ws
      missing-marker _ _ = []

    delayed-object : ObjectExtraposer → Next
    delayed-object r rest = consume (tokens (np-form accusative anticipatory-it)) rest λ ws →
      read-delayed read (implicit-actor (extraposer-verb r) binder generic) ws
        (λ c → next (extrapose-o r anticipatory-it c))

    complements : Next
    complements input =
      choose object-raisers (object-raiser-form t a f) input
        (λ r rest → ecm-pronoun rest ++ note object-np rest ++
          argument read accusative medial rest λ y tail →
            to-vp read (subject-concord y) _ tail (λ b v → next (raise-o-to r y b v))) ++
      choose that-verbs (complement-form t a f) input (λ c rest →
        declarative-complement read rest (λ m y i v → next (declarative-clause c m y i v))) ++
      consume (object-controller-form t a f tellV ∷ []) input (λ rest →
        object read rest λ r tail → declarative-complement read tail (λ m y i v → next (tell-that r m y i v))) ++
      choose question-verbs (complement-form t a f) input indirect ++
      choose gerund-verbs (complement-form t a f) input
        (λ c rest → independent c rest ++
          ing-vp read medial binder rest (λ b v → next (controlled-ing c b v))) ++
      control control-verbs input ++
      consume (complement-form t a f dareV ∷ []) input
        (λ rest → after-to read binder referential rest (λ b v → next (bare-dare b v))) ++
      choose object-controllers (object-controller-form t a f) input
        (λ c rest → object read rest λ y tail →
          to-vp read (subject-concord y) referential tail (λ b v → next (control-o-to c y b v)))

    -- Adjuncts are licensed per use. A purpose clause attaches after
    -- saturation. A depictive can also preserve an open object.
    state : FinishVP referential
    state v rest = note state-position rest ++
      choose state-predicates secondary-form rest (λ d → next (depictive v d))

    description : VP referential closed → Next
    description v rest = state v rest ++ choose descriptions secondary-form rest (λ d → next (depictive v d))
      where
      descriptions = concatMap (λ m → map (secondary-noun (Agreement.number a) m) (nouns count))
        (plain ∷ map modified adjectives)

    purpose-tail : VP referential closed → Next
    purpose-tail w rest with purpose-host w
    ... | just h = read-purpose read binder medial rest (λ m b v → next (purpose-vp h m b v))
    ... | nothing = []

    unary-tail : Unary → Next
    unary-tail v@(lexical-sv u) rest = next (unary v) rest ++
      purpose-tail (unary v) rest ++ describe (VerbFrame.depictive-use (use-frame u))
      where
      describe : Usage → List Result
      describe permitted = description (unary v) rest
      describe _ = []
    unary-tail v rest = next (unary v) rest

    binary-tail : Binary → FinishVP referential
    binary-tail (lexical-svo u) v rest with VerbFrame.depictive-use (use-frame u)
    ... | permitted = next v rest ++ state v rest
    ... | _ = next v rest
    binary-tail _ v rest = next v rest

    directional : HomeMotion → Next
    directional m input = consume ("home" ∷ []) input λ rest →
      next (homeward m) rest ++ purpose-tail (homeward m) rest ++ description (homeward m) rest

    -- The two orders converge on a single gap. With no overt object
    -- there is no evidence for two different particle positions.
    particle-tail : ParticleVerb → Next
    particle-tail v rest =
      consume mark rest (λ tail → next (object-gap verb) tail ++
        consume (self-form binder ∷ []) tail (note (particle-order v)) ++ object read tail following) ++
      consume (self-form binder ∷ []) rest (final (reflexive verb)) ++
      object read rest (λ y → final (transitive verb y))
      where
      verb = phrasal v
      mark = particle-word v ∷ []

      following : NP referential → Next
      following y tail with after-particle y in ok
      ... | true = next (particle-first v y ok) tail ++ amount-tail (object-amount verb) y tail
      ... | false = note (particle-order v) tail

      final : VP referential closed → Next
      final vp tail = note particle-required tail ++ consume mark tail (next vp)

    prep-tail : PrepVerb → Next
    prep-tail v rest = note (prep-position v) rest ++ consume (prep-word v ∷ []) rest
      (λ tail → next (prep-gap v) tail ++ object read tail (λ y → next (with-prep v y)))

    passive-pp : PrepVerb → Next
    passive-pp v rest with prep-passive-use v in ok
    ... | permitted = read-agent read rest (λ z → next (passive-prep v ok z))
    ... | _ = []

    predicate : Head → Next
    predicate lexical input =
      choose link-verbs (link-form t a f) input subject-complement ++
      choose object-extraposers (λ r → predicator-form t a f (extraposer-verb r)) input delayed-object ++
      choose event-verbs (event-form t a f) input event-complement-of ++
      choose (object-predicators adjective-C) (predicator-form t a f) input object-adjective ++
      choose intransitives (unary-form t a f) input unary-tail ++
      consume (measure-verb-form t a f costV ∷ []) input (λ rest → note price-required rest ++
        choose numerals numeral-form rest (λ n ws → read-unit monetary n ws
          (λ m → next (measure-complement costV m)))) ++
      choose home-motions (λ m → unary-form t a f (home-verb m)) input directional ++
      consume (have-form t a f ∷ []) input
        (λ rest → next possess-gap rest ++ object read rest (λ y tail →
          next (possess y) tail ++ amount-tail possessed-amount y tail)) ++
      choose particle-verbs (particle-stem t a f) input particle-tail ++
      choose plain-binaries (binary-form t a f) input
        (λ v rest → binary-tail v (object-gap v) rest ++
          consume (self-form binder ∷ []) rest (next (reflexive v)) ++
          object read rest (λ y tail →
            binary-tail v (transitive v y) tail ++ purpose-tail (transitive v y) tail ++
            recipient-phrase v y tail ++ amount-tail (object-amount v) y tail)) ++
      choose prep-verbs (prep-stem t a f) input prep-tail ++
      choose (object-predicators noun-C) (predicator-form t a f) input
        (λ v rest → object read rest (λ y tail → object read tail
          (λ z → next (object-nominal v y z)))) ++
      complements input
    predicate linking input =
      tough-complement generic input (λ c e s b v → next (tough-to c e s b v)) ++
      choose place-words place-word input (λ p → next (located p)) ++
      choose adjectives adjective-form input (λ c → next (copular c)) ++
      object read input (λ y → next (copular-np y)) ++
      nominal-to read medial input (λ c → next (copular-to c)) ++
      degree-conflict input ++ concatMap (λ c → compare-adjective c input) comparisons ++
      choose numerals numeral-form input (λ n rest →
        read-unit temporal n rest scaled ++ read-unit spatial n rest scaled) ++
      concatMap (λ g → choose adjectives (grade-form g) input (λ adj → next (graded g adj))) grades ++
      choose fixed-complements (unary-form t a f) input (λ v → next (unary v)) ++
      control control-adjectives input ++
      concatMap (λ d → choose gradables (degree-form d) input (λ c tail →
        next (degree-adjective d c) tail ++ note to-or-for tail ++
        modifier-to read binder tail (λ m → next (degree-to d c m)))) (tooDeg ∷ enoughDeg ∷ [])
    predicate passive-head input =
      choose prep-verbs (prep-form t a f) input passive-pp ++
      choose binaries (binary-form t a f) input (λ v rest →
        next (passive v) rest ++
        consume ("by" ∷ []) rest (λ tail → object read tail (λ y → next (passive-by v y)))) ++
      consume ("admitted" ∷ "to" ∷ []) input (λ rest →
        next admitted-to-gap rest ++ object read rest (λ y → next (admitted-to y)))

  local-vp : Grammar → ReadVP
  local-vp read referential t a h f input next = predicate read t a f next h input
  local-vp read extraposed t a linking f input next =
    read-delayed read generic input (λ c → next (extrapose-s c))
  local-vp read weather t a lexical f input next = consume (rain-form t (verb-agr a) f ∷ []) input (next rain)
  local-vp read existential t a linking f input next =
    consume ("a" ∷ "problem" ∷ []) input (next be-a-problem)
  local-vp read eventive t a linking f input next =
    choose clause-adjectives clause-adjective-form input (λ c → next (clause-property c)) ++
    nominal-to read medial input (λ c → next (equate-clauses c)) ++
    nominal-ing read medial a input (λ g → next (equate-ing g))
  local-vp _ _ _ _ _ _ _ _ = []

  raising : Grammar → ReadVP
  raising read k t a h f input next = choose (entries h) (raiser-form t (verb-agr a) f) input
    (λ r rest → to-vp read a k rest (λ b v → next (raise-s-to r b v)))
    where
    entries : Head → List SubjectRaiser
    entries lexical = raising-verbs
    entries linking = raising-adjectives
    entries passive-head = []

  read-vp : Grammar → ReadVP
  read-vp read k t a h f input next =
    note (expected h f) input ++
    raised-passive read k t a h f input (attach read next) ++
    local-vp read k t a h f input (attach read next) ++
    raising read k t a h f input (attach read next)
    where
    expected : Head → VerbForm → Expectation
    expected linking _ = be-complement
    expected _ finite = finite-verb (verb-agr a)
    expected _ form = selected-verb form

  -- A recursive call follows at least one word of the containing predicate
  -- or nominal. Siblings each receive the same remaining depth.
  readers : Nat → Grammar
  readers zero = grammar (λ _ _ _ _ _ _ _ → []) (λ _ _ _ _ → [])
  readers (suc n) = grammar (read-vp smaller) (read-np smaller)
    where smaller = readers n

-- A standalone nominative phrase has no initial capitalization or punctuation.
parse-np : String → List (NP referential)
parse-np s = Search.Grammar.np (Search.readers (NP referential) ignore (length input)) nominative medial input finish
  where
  input = tokens s
  finish : NP referential → List String → List (NP referential)
  finish x [] = x ∷ []
  finish x (_ ∷ _) = []

-- A quantity in isolation carries its dimension but has no syntactic
-- role until a verb, adjective or adjunct construction selects it.
data MeasurePhrase : Set where
  quantity-phrase : ∀ {d} → Measure d → MeasurePhrase

parse-measure : String → List MeasurePhrase
parse-measure s = choose numerals numeral-form (tokens s) λ n rest →
  concatMap (λ d → Search.read-unit MeasurePhrase ignore d n rest
    (λ where m [] → quantity-phrase m ∷ [] ; _ (_ ∷ _) → []))
    (temporal ∷ spatial ∷ monetary ∷ [])

-- Exclamative and concessive phrases have their own entry point.
-- In particular, licensing "what a good book" must not license it as
-- the ordinary direct object of a verb.
parse-front-degree : String → List FrontDegree
parse-front-degree s with tokens s
... | [] = []
... | lead ∷ ws = choose (front-candidates lead ws) front-degree-form (lead ∷ ws)
  (λ where p [] → p ∷ [] ; _ (_ ∷ _) → [])

data End : Set where
  statement-end question-end exclamation-end : End
  quoted-end : QuoteStyle → End

module Sentences (Result : Set) (note : Note Result) (accept : Analysis → List Result) where
  open Search Result note

  finish : (s : Sentence) → ClauseForm s → Next
  finish s form [] = accept (analysis s form)
  finish _ _ rest@(_ ∷ _) = note clause-end rest

  connected-clause : Grammar → Connector → List String → FinishClause → List Result
  connected-clause read c input next = subject-note (purpose-connector c) ++
    finite-clause read declarative [] medial input next
    where
    subject-note : Bool → List Result
    subject-note true = note finite-purpose-subject input
    subject-note false = []

  -- Try the marked inflection only where the indicative would use was.
  -- For you/we/they, the ordinary past already supplies the same string.
  marked-if : Grammar → List String →
    (∀ {l} (y : NP l) (j : Inflection) (w : VP l closed) → were-slot j (head w) ≡ true → Next) →
    List Result
  marked-if read input next = subject read medial input look
    where
    look : ∀ {l} → NP l → Next
    look {l} y rest with be-form past (agreement y) finite | leads (at-verb [] rest) [] rest
    ... | "was" | "were" ∷ _ = concatMap try-form
        (infl past positive no-modal simple-aspect ∷ infl past negative no-modal simple-aspect ∷
         infl past positive no-modal progressive ∷ infl past negative no-modal progressive ∷ [])
      where
      check : (j : Inflection) → VP l closed → Next
      check j w tail with were-slot j (head w) in slot
      ... | true = next y j w slot tail
      ... | false = []

      try-form : Inflection → List Result
      try-form j = finite-at (at-verb [] rest) read were-layout (subject-concord y) [] rest j
        (closed-only (check j))
    ... | _ | _ = []

  finish-were : ∀ {k l} → Placement → NP k → VP k closed → Inflection →
    NP l → (j : Inflection) → (w : VP l closed) → were-slot j (head w) ≡ true → Next
  finish-were pos x v i y j w slot rest with remote-result i in license
  ... | true = finish (linked x v (subordinate ifC) y j w) (were-if pos i slot license) rest
  ... | false = note (check-consequent pos (length (tokens (np-form nominative x)))) rest

  -- VP ellipsis supplies a new subject of the antecedent's required kind.
  subject-of-kind : Grammar → (k : SubjectKind) → List String → (NP k → Next) → List Result
  subject-of-kind read referential = Grammar.np read nominative medial
  subject-of-kind read weather = choose (it ∷ []) (np-form nominative)
  subject-of-kind read extraposed = choose (anticipatory-it ∷ []) (np-form nominative)
  subject-of-kind read existential = choose (there ∷ []) (np-form nominative)
  subject-of-kind read eventive = event-subject read medial

  module _ (read : Grammar) {k : SubjectKind} (x : NP k) (v : VP k closed) where
    shared : Inflection → Connector → Next
    shared i@(infl t positive no-modal simple-aspect) (coordinate c) rest =
      -- A shared subject is not adjacent to the second verb.
      finite-at [] read (body-layout declarative) (subject-concord x) [] rest i
        (closed-only (λ w → finish (linked x v (coordinate c) x i w) (share-subject t)))
    shared _ _ _ = []

    elided : Inflection → Connector → Next
    elided i@(infl t positive m a) (coordinate andC) rest =
      subject-of-kind read k rest λ y tail →
        consume (tokens (ellipsis-text (agreement y) i v)) tail
          (finish (linked x v (coordinate andC) y i v) (elide-vp t m a))
    elided _ _ _ = []

    final-were : Inflection → Connector → Next
    final-were i (subordinate ifC) rest = marked-if read rest (finish-were after-main x v i)
    final-were _ _ _ = []

    following : Inflection → Connector → Next
    following i c rest =
      connected-clause read c rest
        (λ y j → closed-only (λ w → finish (linked x v c y j w) (connect i))) ++
      final-were i c rest ++ shared i c rest ++ elided i c rest

  after-ever-main : ∀ {k} → Grammar → (x : NP k) → VP k closed → (a : Maybe Frequency) →
                    (i : Inflection) → MainLicense a i → Next
  after-ever-main read x v a i ok [] = []
  after-ever-main read x v a i ok ("," ∷ rest) = read-ever read medial rest
    (λ m e → finish (with-ever x v a m e) (ever-order final-ever i ok))
  after-ever-main read x v a i ok rest = concatMap try (suffix-ever ∷ no-matter ∷ [])
    where
    try : EverMarker → List Result
    try m = read-circumstance read m medial rest λ _ c y j w →
      finish (with-ever x v a m (adverbial-ever c y j w)) (ever-order integrated-ever i ok)

  complete : Grammar → Mood → FinishClause
  complete read interrogative x i = closed-only (λ v → finish (simple x v) (question (clause i)))
  complete read declarative x i = closed-only λ v rest →
    finish (simple x v) (statement (clause i)) rest ++
    after-ever-main read x v nothing i plain-main rest ++
    consume ("," ∷ "which" ∷ []) rest (λ tail →
      finite-vp read (body-layout declarative) (pronoun-concord itP) [] tail
        (λ j → closed-only (λ w → finish (clause-relative x v j w) (commenting i)))) ++
    choose connectors connector-form rest (following read x v i) ++
    consume ("," ∷ []) rest (λ tail → read-supplement read medial x tail
      (λ p → finish (supplemented x v p) (with-participle after-main i)))

  -- Look ahead for the matrix NP so a fronted reflexive can agree
  -- with its controller. Only record checkpoints once that NP is bound.
  initial-adjunct : Grammar → Next
  initial-adjunct read input = find-comma input
    where
    finish-purpose : NP referential → PurposeMarker closed → Aspect → VP referential closed →
                     Inflection → VP referential closed → Next
    finish-purpose x m a v i w rest with purpose-host w
    ... | just h = finish (simple x (purpose-vp h m a v)) (initial-purpose i) rest
    ... | nothing = note purpose-main rest

    -- Require the entire initial clause to end at the very comma
    -- used to find the controller. No open gap crosses this boundary.
    initial-to : ∀ {k} → NP k → List String → Next
    initial-to {referential} x right tail = read-purpose read (subject-concord x) capitalize input complete-purpose
      where
      complete-purpose : FinishPurpose
      complete-purpose {closed} m a v rest = consume ("," ∷ right) rest λ _ →
        finite-vp read (verb-layout declarative) (subject-concord x) [] tail λ i →
          closed-only (finish-purpose x m a v i)
      complete-purpose _ _ _ = note required-object
    initial-to _ _ _ = []

    find-comma : Next
    find-comma [] = []
    find-comma ("," ∷ right) =
      Search.subject Result ignore (Search.readers Result ignore (length right)) medial right λ x tail →
        initial-to x right tail ++
        read-supplement read capitalize x input λ p rest →
          consume ("," ∷ right) rest λ _ →
            finite-vp read (verb-layout declarative) (subject-concord x) [] tail λ i →
              closed-only λ v → finish (supplemented x v p) (with-participle before-main i)
    find-comma (_ ∷ ws) = find-comma ws

  after-adjunct : List String → Next → List Result
  after-adjunct ("," ∷ rest) next = next rest
  after-adjunct rest _ = note conditional-comma rest

  initial-were : Grammar → Subordinator → Next
  initial-were read ifC rest = marked-if read rest λ y j w slot tail →
    after-adjunct tail λ main-words →
      finite-clause read declarative [] medial main-words λ x i →
        closed-only λ v → finish-were before-main x v i y j w slot
  initial-were _ _ _ = []

  preposed : Grammar → Next
  preposed read input =
    choose subordinators (λ c → capitalize (connector-form (subordinate c))) input λ c rest →
      initial-were read c rest ++ connected-clause read (subordinate c) rest λ y j →
        closed-only λ w tail → after-adjunct tail λ main-words →
          finite-clause read declarative [] medial main-words λ x i →
            closed-only λ v → finish (linked x v (subordinate c) y j w) (fronted i)

  -- Do carries agreement, leaving a bare lexical predicate. Keep
  -- ordinary negative do and interrogative do on their usual paths.
  read-emphatic : ∀ {k} → Grammar → NP k → Next
  read-emphatic {k} read x input = choose (present ∷ past ∷ [])
    (λ t → aux-form t (agreement x) support) input λ t rest →
      note emphatic-verb rest ++ Grammar.vp read k t (subject-concord x) lexical bare rest (closed-only (check t))
    where
    check : Tense → VP k closed → Next
    check t v with head v in eq
    ... | lexical = finish (simple x v) (emphatic t eq)
    ... | _ = λ _ → []

  FinishFrequency : SubjectKind → Set
  FinishFrequency k = Frequency → (i : Inflection) → Inflection.polarity i ≡ positive → VP k closed → Next

  frequency-vp : ∀ {k} → Grammar → FrequencyPosition → Frequency → NP k → List String →
                 FinishFrequency k → Next
  frequency-vp {k} read pos a x front done rest =
    finite-with frequency-licensed read (frequency-layout pos a) (subject-concord x) front rest
      (λ i → closed-only (check i))
    where
    check : (i : Inflection) → VP k closed → Next
    check i v with Inflection.polarity i in eq
    ... | positive = done a i eq v
    ... | negative = λ _ → []

  -- In middle position the adverb follows the first auxiliary (or
  -- finite be), but precedes a lexical verb without an auxiliary.
  read-middle : ∀ {k} → Grammar → NP k → FinishFrequency k → Next
  read-middle read x done [] = []
  read-middle read x done input@(_ ∷ tail) = concatMap try frequencies
    where
    try : Frequency → List Result
    try a = consume (frequency-words a []) input match ++ consume (frequency-words a []) tail match
      where
      match : Next
      match _ = frequency-vp read mid-position a x [] done input

  main-after-ever : Grammar → EverMarker → EverClause → Next
  main-after-ever read m e ("," ∷ ws) = finite-subject read [] medial ws λ x rest →
    finite-vp read (body-layout declarative) (subject-concord x) [] rest
      (λ i → closed-only (λ v → finish (with-ever x v nothing m e) (ever-order initial-ever i plain-main))) ++
    read-middle read x (middle x) rest
    where
    middle : ∀ {k} → NP k → FinishFrequency k
    middle x a i ok v = finish (with-ever x v (just a) m e) (ever-order initial-ever i (positive-main ok))
  -- A nominal can itself be the subject. Prefer an agreement error
  -- unless a new subject suggests that the comma was omitted.
  main-after-ever read suffix-ever (nominal-ever _ _ _) rest =
    subject read medial rest (λ _ _ → note ever-comma rest)
  main-after-ever _ _ _ rest = note ever-comma rest

  -- Keep speculative subject searches from reporting unrelated -ing
  -- diagnostics when an auxiliary or a cleft marker is missing.
  look-subject : List String → (∀ {k} → NP k → Next) → List Result
  look-subject ws = Search.subject Result ignore (Search.readers Result ignore (length ws)) medial ws

  read-inversion : Grammar → Next
  read-inversion read input = concatMap try frequencies
    where
    inverted : Frequency → Next
    inverted a [] = note negative-inversion []
    inverted a rest@(aux ∷ ws) = note negative-inversion rest ++
      look-subject ws (λ x → frequency-vp read initial-position a x (aux ∷ [])
        (λ f i ok v → finish (frequent f x v) (frequency-form initial-position i ok)))

    try : Frequency → List Result
    try a with frequency-words a []
    ... | [] = []
    ... | w ∷ ws = consume (capitalize w ∷ ws) input (inverted a)

  -- A cleft has its own matrix it and copula. The focus supplies
  -- the missing argument of an independently inflected dependency.
  finish-cleft : Tense → Polarity → Case → (x : NP referential) → Inflection →
                 (d : Dependency) → CleftMarker x d → Next
  finish-cleft t p accusative x i d mark = finish (cleft x i d) (it-cleft t p ordinary-focus mark)
  finish-cleft t p nominative x@(pro _) i d@(subject-site _) mark =
    finish (cleft x i d) (it-cleft t p formal-focus mark)
  finish-cleft _ _ nominative _ _ _ _ = λ _ → []

  cleft-tail : Grammar → Tense → Polarity → Case → NP referential → Next
  cleft-tail read t p c x rest =
    consume ("that" ∷ []) rest (λ ws → dependency read declarative b ws
      (λ i d → done i d cleft-that)) ++ personal-cleft ++
    -- Only non-subject sites may omit the marker.
    object-cleft cleft-zero rest
    where
    b = cleft-concord c x

    done : (i : Inflection) → (d : Dependency) → CleftMarker x d → Next
    done = finish-cleft t p c x

    object-cleft : (∀ {k g} {e : NonSubject g} {y : NP k} {v} → CleftMarker x (object-site e y v)) → Next
    object-cleft marker ws = note cleft-subject-marker ws ++ look-subject ws λ y tail →
      finite-vp read (body-layout declarative) (subject-concord y) [] tail (λ i →
        open-only λ e v → done i (object-site e y v) marker)

    personal-cleft : List Result
    personal-cleft with focus-class x in eq
    ... | personal =
      consume ("who" ∷ []) rest (λ ws → dependency read declarative b ws
        (λ i d → done i d (cleft-who eq))) ++
      consume ("whom" ∷ []) rest (object-cleft (cleft-whom eq))
    ... | nonpersonal = consume ("who" ∷ []) rest (λ _ → note cleft-person rest) ++
                        consume ("whom" ∷ []) rest (λ _ → note cleft-person rest)

  read-cleft : Grammar → Next
  read-cleft read ("It" ∷ rest) = at-tense present ++ at-tense past
    where
    formal : Tense → Polarity → FinishNP
    formal t p x@(pro _) ws with primStringEquality (np-form nominative x) (np-form accusative x)
    ... | true = []
    ... | false = cleft-tail read t p nominative x ws
    formal _ _ _ _ = []

    copula : Tense → Polarity → List Result
    copula t p = concatMap (λ order → consume (Layout.after order) rest λ ws →
      object read ws (cleft-tail read t p accusative) ++
      choose atomic-nominals (np-form nominative) ws (formal t p)) (variants (at-verb [] rest) (cleft-be t p))

    at-tense : Tense → List Result
    at-tense t = copula t positive ++ copula t negative
  read-cleft _ _ = []

  -- A correlative requires two overt degree phrases, both followed
  -- by an uninverted subject and a locally inflected predicate.
  scale-clause : Grammar → List String → (ScaleClause → Next) → List Result
  scale-clause read input next =
    choose (moreT ∷ lessT ∷ []) trend-form input (finite-scale amount) ++
    choose adverbs adverb-higher input (finite-scale manner-scale) ++
    choose adjectives comparative-form input (λ a rest → Grammar.np read nominative medial rest λ x ws →
      choose tenses (λ t → be-form t (agreement x) finite) ws (λ t → next (property-change a x t)))
    where
    tenses = present ∷ past ∷ []

    amount : Trend → NP referential → Tense → FinishVP referential
    amount d x t {direct-object} v = next (amount-change d x t v)
    amount d x t {closed} v = next (extent-change d x t v)
    amount d x t {prep-object} v = note required-object

    manner-scale : Adverb → NP referential → Tense → FinishVP referential
    manner-scale a x t = closed-only (λ v → next (manner-change a x t v))

    finite-scale : ∀ {A : Set} → (A → NP referential → Tense → FinishVP referential) → A → Next
    finite-scale build a rest = Grammar.np read nominative medial rest λ x ws →
      concatMap (λ t → finite-at [] read (body-layout declarative) (subject-concord x) [] ws
        (simple-positive t) (build a x t)) tenses

  read-pair : Grammar → Next
  read-pair read ("The" ∷ ws) = scale-clause read ws λ p tail →
    note paired-comparison tail ++ consume ("," ∷ "the" ∷ []) tail λ rest →
      note paired-comparison rest ++ scale-clause read rest (λ q → finish (correlative p q) paired)
  read-pair _ _ = []

  plain-start : Grammar → Next
  plain-start read input = finite-subject read [] capitalize input λ x rest →
    finite-vp read (verb-layout declarative) (subject-concord x) [] rest (complete read declarative x) ++
    read-emphatic read x rest ++ read-middle read x (λ a i ok v tail →
      finish (frequent a x v) (frequency-form mid-position i ok) tail ++
      after-ever-main read x v (just a) i (positive-main ok) tail) rest

  exclamations : Grammar → ExclamationMark → Next
  exclamations read mark [] = []
  exclamations read mark input@(lead ∷ ws) = intro lead ++
    choose (front-candidates (lower lead) ws) (λ p → capitalize (front-degree-form p)) input match
    where
    intro : String → List Result
    intro "What" = note what-degree ws
    intro "How" = note how-degree ws
    intro _ = []

    short : (p : FrontDegree) → exclamatory-front p ≡ true → ExclamationMark → Next
    short p ok bang [] = finish (short-exclamation p ok) exclaim-alone []
    short _ _ _ _ = []

    match : FrontDegree → Next
    match p rest with exclamatory-front p in ok
    ... | false = []
    ... | true = short p ok mark rest ++
      degree-body read declarative p rest (λ b → finish (exclamation p b) (exclaim mark))

  -- Try both readings of silent you. A reflexive can select one
  -- locally, and the reporting clause can constrain it at the boundary.
  read-command : Grammar → List String → (Command → Next) → List Result
  read-command read input next = nonfinite-start capitalize input λ ws →
    concatMap (λ p → consume (courtesy-words p) ws (start p)) (plain-command ∷ please ∷ [])
    where
    body : Courtesy → Polarity → Next
    body p q ws = hint p q ++ match singular ++ match plural
      where
      hint : Courtesy → Polarity → List Result
      hint plain-command positive = []
      hint _ _ = note imperative-base ws

      match : Number → List Result
      match n = nonfinite read (pronoun-concord (addressee n)) (infinitive simple-aspect) referential ws
        (closed-only (λ v → next (command p q n v)))

    start : Courtesy → Next
    start p ws = body p positive ws ++
      concatMap (λ l → consume (Layout.after l) ws (body p negative))
        (variants (at-verb [] ws) (layout [] (command-aux negative) bare))

  standalone-command : Grammar → ExclamationMark → Next
  standalone-command read mark input = read-command read input λ c → finish (imperative c) (issue mark)

  -- The closing quote selects the style. The inner clause consumes
  -- its own end mark, including the question mark after inversion.
  quotation : Grammar → List String → (Quotation → List Result) → List Result
  quotation read [] done = note quote-endmark []
  quotation read input@(aux ∷ rest) done with primStringEquality (capitalize aux) aux
  ... | false = note quote-capital input
  ... | true =
    finite-clause read declarative [] capitalize input
      (λ x i → closed-only (λ v → end-quote "." (quote-statement x i v))) ++
    finite-clause read interrogative (aux ∷ []) medial rest
      (λ x i → closed-only (λ v → end-quote "?" (quote-polar x i v))) ++
    wh-body read interrogative capitalize input (λ i b → end-quote "?" (quote-query i b)) ++
    adverb-body read interrogative capitalize input (λ i b → end-quote "?" (quote-adverb i b)) ++
    read-command read input (λ c tail →
      end-quote "." (quote-directive c period) tail ++ end-quote "!" (quote-directive c bang) tail)
    where
    end-quote : String → Quotation → Next
    end-quote mark q tail = note quote-endmark tail ++ consume (mark ∷ []) tail λ where
      [] → done q
      (_ ∷ _) → []

  direct-report : Grammar → QuoteStyle → Next
  direct-report read style input = Grammar.np read nominative capitalize input
    (λ x rest → concatMap (at-tense x rest) (present ∷ past ∷ []))
    where
    complete-quote : NP referential → Tense → Reporter → Quotation → List Result
    complete-quote x t r q with allows-quote r q in ok
    ... | false = note quote-kind []
    ... | true with quote-agreement r q in same
    ...   | false = note command-number []
    ...   | true = finish (direct-speech x r q ok) (quoted same t style) []

    at-tense : NP referential → List String → Tense → List Result
    at-tense x rest t =
      consume (complement-form t a finite sayV ∷ []) rest (λ tail →
        start (report-say nothing) tail ++ consume ("to" ∷ []) tail
          (λ ws → object read ws (λ y → start (report-say (just y))))) ++
      consume (complement-form t a finite askV ∷ []) rest (λ tail →
        start (report-ask nothing) tail ++ object read tail (λ y → start (report-ask (just y)))) ++
      consume (object-controller-form t a finite tellV ∷ []) rest
        (λ tail → object read tail (λ y → start (report-tell y)))
      where
      a = agreement x
      start : Reporter → Next
      start r tail = note quote-boundary tail ++ consume ("," ∷ opening style ∷ []) tail
        (λ ws → quotation read ws (complete-quote x t r))

  candidates : End → List String → List Result
  candidates (quoted-end style) input = direct-report (readers (length input)) style input
  candidates exclamation-end input =
    note exclamation-start input ++ exclamations read bang input ++ standalone-command read bang input
    where read = readers (length input)
  candidates statement-end input =
    plain-start read input ++ preposed read input ++ initial-adjunct read input ++
    read-inversion read input ++ read-cleft read input ++ read-pair read input ++
    exclamations read period input ++ read-ever read capitalize input (main-after-ever read) ++
    standalone-command read period input
    where read = readers (length input)
  candidates question-end [] = []
  candidates question-end input@(aux ∷ rest) =
    finite-clause read interrogative (aux ∷ []) medial rest (complete read interrogative) ++
    wh-body read interrogative capitalize input (λ i b → finish (wh-query b) (ask i)) ++
    adverb-body read interrogative capitalize input (λ i b → finish (adverbial-question b) (ask-adverb i)) ++
    how-body read interrogative capitalize input (λ p ok b → finish (how-question p ok b) ask-how)
    where read = readers (length input)

  -- Separate the final punctuation before looking for a complete clause.
  sentences : List String → List String → List Result
  sentences [] _ = []
  sentences ("." ∷ []) rev = candidates statement-end (reverse rev [])
  sentences ("?" ∷ []) rev = candidates question-end (reverse rev [])
  sentences ("!" ∷ []) rev = candidates exclamation-end (reverse rev [])
  sentences ("\"" ∷ []) rev = candidates (quoted-end straight-quotes) (reverse rev [])
  sentences ("”" ∷ []) rev = candidates (quoted-end curly-quotes) (reverse rev [])
  sentences (w ∷ ws) rev = sentences ws (w ∷ rev)

private
  -- Diagnose unknown words independently of case, position and agreement.
  verb-forms : Tense → Agreement → VerbForm → List String
  verb-forms t a f = be-form t a f ∷ have-form t a f ∷
    rain-form t a f ∷ measure-verb-form t a f costV ∷
    (map (link-form t a f) link-verbs ++ map (prep-form t a f) prep-verbs ++
     map (raiser-form t a f) (raising-verbs ++ raising-adjectives) ++
     map (complement-form t a f) that-verbs ++ map (complement-form t a f) gerund-verbs ++
     map (complement-form t a f) question-verbs ++
     map (complement-form t a f) (control-verbs ++ control-adjectives) ++
     map (object-raiser-form t a f) object-raisers ++
     map (event-form t a f) event-verbs ++
     map (object-controller-form t a f) object-controllers ++
     map (unary-form t a f) (intransitives ++ fixed-complements) ++
     map (binary-form t a f) binaries ++
     map (predicator-form t a f) (object-predicators adjective-C) ++
     map (predicator-form t a f) (object-predicators noun-C))

  finite-forms : Tense → List String
  finite-forms t = concatMap modal-words (modals t) ++ concatMap
    (λ a → aux-form t a support ∷ verb-forms t a finite)
    (agr first singular ∷ agr third singular ∷ agr third plural ∷ [])

  -- The JS backend uses a stack frame for each recursive list step.
  -- Bound the depth of a failed lookup by keeping each paradigm separate.
  word-groups : List (List String)
  word-groups =
    map question-adverb question-adverbs ∷
    ("whoever" ∷ "whatever" ∷ "whichever" ∷ "whenever" ∷ "wherever" ∷ "matter" ∷ "first" ∷
     "whose" ∷ "whom" ∷ "who" ∷ "what" ∷ "however" ∷ "which" ∷ "to" ∷ "for" ∷ "by" ∷
     "not" ∷ "cannot" ∷ "that" ∷ "too" ∷ "admitted" ∷ "in this class" ∷ "enough" ∷ "so" ∷ "less" ∷
     "such" ∷ "no" ∷ "both" ∷ "all" ∷ "half" ∷ "please" ∷ "with" ∷ "home" ∷
     "more" ∷ "most" ∷ "fewer" ∷ "much" ∷ "twice" ∷ "of the three" ∷ "than" ∷ "as" ∷ "many" ∷ []) ∷
    map numeral-form numerals ∷ map place-word place-words ∷ map time-word time-words ∷
    map short-form reductions ∷ map possessive-form personal-refs ∷ map activity-form activity-nouns ∷
    map marker-form polar-markers ∷ map connector-form connectors ∷ map purpose-intro purpose-intros ∷
    map adverb-form adverbs ∷ map adverb-higher adverbs ∷ map adverb-highest adverbs ∷
    map adjective-form adjectives ∷ map comparative-form adjectives ∷ map superlative-form adjectives ∷
    map tough-form tough-adjectives ∷ map clause-adjective-form clause-adjectives ∷
    map finite-adjective-form finite-adjectives ∷ map pre-form pre-participles ∷
    map (np-form nominative) atomic-nominals ∷ map (np-form accusative) atomic-nominals ∷
    map (λ x → self-form (subject-concord x)) atomic-nominals ∷
    (with-determiners (λ {c} d → map (λ n → np-form nominative (common d plain n)) (nouns c) ∷ []) ++
     finite-forms present ∷ finite-forms past ∷
     map (verb-forms present (agr third singular)) (bare ∷ ing ∷ participle ∷ []))

  -- Multi-word forms contribute individual tokens to the known words.
  vocabulary : List (List (List String))
  vocabulary = map (λ a → frequency-words a []) frequencies ∷
               map (map (λ phrase → map lower (tokens phrase))) word-groups

  data Checkpoint : Set where
    at : Expectation → List String → Checkpoint

  -- Keep the furthest checkpoint. Most ties use the order of alternatives
  -- in the grammar. Positions count tokens, excluding final punctuation.
  shorter : List String → List String → Bool
  shorter [] (_ ∷ _) = true
  shorter _ [] = false
  shorter (_ ∷ xs) (_ ∷ ys) = shorter xs ys

  -- Prefer a recognized agreement or marker conflict to an unfinished
  -- nominal or another possible verb chain at the same position.
  at-least-as-far : List String → List String → Bool
  at-least-as-far xs ys with shorter ys xs
  ... | true = false
  ... | false = true

  prefer : Expectation → Expectation → List String → List String → Bool
  prefer (conjunct-np _) _ = at-least-as-far
  prefer (conjunct-case _) _ = at-least-as-far
  prefer (negative-agreement _) _ = at-least-as-far
  prefer (inverted-agreement _) _ = at-least-as-far
  -- A saturated Tough complement explains the missing gap even when
  -- its verb could also begin a longer perception construction.
  prefer imperative-base _ = at-least-as-far
  prefer negative-to _ = at-least-as-far
  prefer purpose-main _ = at-least-as-far
  prefer finite-purpose-subject _ = at-least-as-far
  prefer (purpose-link _) _ = at-least-as-far
  prefer required-gap _ = at-least-as-far
  prefer apposition-comma _ = at-least-as-far
  prefer relative-comma _ = at-least-as-far
  prefer (aside-marker _) _ = at-least-as-far
  prefer repeated-prep _ = at-least-as-far
  prefer (fronted-particle _) _ = at-least-as-far
  prefer (particle-order _) _ = at-least-as-far
  prefer particle-required noun-tail = at-least-as-far
  prefer (prep-position _) _ = at-least-as-far
  prefer (amount-head _) clause-end = at-least-as-far
  prefer whose-head clause-end = at-least-as-far
  prefer whom-subject _ = at-least-as-far
  prefer (pp-marker _) clause-end = at-least-as-far
  prefer content-that _ = at-least-as-far
  -- After have, the perfect analysis competes with lexical have + NP.
  prefer (selected-verb participle) object-np = at-least-as-far
  prefer (infinitival-evaluation _) _ = at-least-as-far
  prefer missing-as _ = at-least-as-far
  prefer unexpected-as _ = at-least-as-far
  prefer finite-case _ = at-least-as-far
  prefer conditional-comma _ = at-least-as-far
  prefer (measure-number _ _) _ = at-least-as-far
  prefer (measure-adjective _) _ = at-least-as-far
  prefer (measure-unit _ _) clause-end = at-least-as-far
  prefer every-interval clause-end = at-least-as-far
  prefer (excluded-state _) clause-end = at-least-as-far
  prefer (unassessed-state _) clause-end = at-least-as-far
  prefer (comparison-aux _) clause-end = at-least-as-far
  prefer quote-boundary _ = at-least-as-far
  prefer quote-endmark _ = at-least-as-far
  prefer (adverb-agreement _) _ = at-least-as-far
  prefer adverb-order subject-np = at-least-as-far
  prefer (adverb-conflict _) _ = at-least-as-far
  prefer embedded-order subject-np = at-least-as-far
  prefer ever-site subject-np = at-least-as-far
  prefer ever-comma _ = at-least-as-far
  prefer exclamation-start subject-np = at-least-as-far
  prefer (degree-order _) _ = at-least-as-far
  prefer comparison-case clause-end = at-least-as-far
  prefer comparison-degree _ = at-least-as-far
  prefer comparison-than clause-end = at-least-as-far
  prefer comparison-as clause-end = at-least-as-far
  prefer paired-comparison _ = at-least-as-far
  prefer cleft-person _ = at-least-as-far
  prefer cleft-subject-marker clause-end = at-least-as-far
  prefer _ _ xs ys = shorter xs ys

  furthest : Checkpoint → List Checkpoint → Checkpoint
  furthest best [] = best
  furthest best@(at previous xs) (p@(at e ys) ∷ ps) with prefer e previous ys xs
  ... | true = furthest p ps
  ... | false = furthest best ps

  -- The consequent is checked only once both clauses are complete.
  -- Move the focus back to its finite verb, including in final if order.
  focus-verb : Nat → List String → List String → Expectation → Diagnostic
  focus-verb (suc n) acc (w ∷ ws) e = focus-verb n (w ∷ acc) ws e
  focus-verb _ acc ws e = stopped (reverse acc []) ws e

  after-comma : Nat → List String → List String → Expectation → Diagnostic
  after-comma n acc ("," ∷ ws) e = focus-verb n ("," ∷ acc) ws e
  after-comma n acc (w ∷ ws) e = after-comma n (w ∷ acc) ws e
  after-comma _ acc [] e = stopped (reverse acc []) [] e

  -- These conflicts are recognized after matching the offending word.
  highlight : List String → List String → Expectation → Diagnostic
  highlight acc rest (check-consequent before-main n) = after-comma n [] (reverse acc rest) remote-consequent
  highlight acc rest (check-consequent after-main n) = focus-verb n [] (reverse acc rest) remote-consequent
  highlight acc@("'d" ∷ _) rest (selected-verb _) = stopped (reverse acc []) rest contracted-d
  highlight (w ∷ acc) rest (check-wh-subject a) = stopped (reverse acc []) (w ∷ rest) (finite-verb a)
  -- Count the pronoun before comparing with a possessive + missing
  -- noun ("her"), then point back to the misplaced pronoun.
  highlight (w ∷ acc) rest e@(conjunct-case _) = stopped (reverse acc []) (w ∷ rest) e
  highlight (w ∷ acc) rest e@(particle-order _) = stopped (reverse acc []) (w ∷ rest) e
  highlight (w ∷ acc) rest comparison-case = stopped (reverse acc []) (w ∷ rest) comparison-case
  highlight (w ∷ acc) rest missing-as = stopped (reverse acc []) (w ∷ rest) missing-as
  highlight (w ∷ acc) rest unexpected-as = stopped (reverse acc []) (w ∷ rest) unexpected-as
  highlight (w ∷ acc) rest ecm-case = stopped (reverse acc []) (w ∷ rest) ecm-case
  highlight (w ∷ acc) rest finite-case = stopped (reverse acc []) (w ∷ rest) finite-case
  highlight acc rest e = stopped (reverse acc []) rest e

  locate : List String → List String → Checkpoint → Diagnostic
  locate [] acc (at e rest) = highlight acc rest e
  locate xs@(w ∷ ws) acc p@(at e rest) with shorter rest xs
  ... | false = highlight acc rest e
  ... | true = locate ws (w ∷ acc) p

  trace : Note Checkpoint
  -- Inspect the wider inventory only on failure, and only when the
  -- adjective stands alone. It might otherwise start a nominal adjunct.
  trace state-position rest = choose adjectives adjective-form rest status
    where
    status : Adjective → List String → List Checkpoint
    status a (_ ∷ _) = []
    status a [] with state-use a
    ... | permitted = []
    ... | excluded = at (excluded-state a) rest ∷ []
    ... | undecided = at (unassessed-state a) rest ∷ []
  -- Only diagnose V NP P if the NP really is followed by the selected P.
  trace (prep-position v) rest =
    Search.Grammar.np (Search.readers Checkpoint ignore (length rest)) accusative medial rest
      (λ _ tail → consume (prep-word v ∷ []) tail (λ _ → at (prep-position v) rest ∷ []))
  trace e rest = at e rest ∷ []

  explain : End → List String → Diagnostic
  explain ending input = restore input [] (locate parts []
    (furthest (at subject-np parts) (Sentences.candidates Checkpoint trace (λ _ → []) ending parts)))
    where
    parts = prepare input

    -- Only completed source words count. If agreement fails at 's,
    -- highlight the whole word, including the subject it attaches to.
    restore : List String → List String → Diagnostic → Diagnostic
    restore [] rev (stopped _ _ e) = stopped (reverse rev []) [] e
    restore xs@(_ ∷ _) rev (stopped [] _ e) = stopped (reverse rev []) xs e
    restore xs@(w ∷ ws) rev (stopped (_ ∷ used) rest e) with word-parts w [] | used
    ... | _ ∷ _ ∷ _ | [] = stopped (reverse rev []) xs e
    ... | _ ∷ _ ∷ _ | _ ∷ tail = restore ws (w ∷ rev) (stopped tail rest e)
    ... | _ | _ = restore ws (w ∷ rev) (stopped used rest e)

  check-format : List String → List String → Diagnostic
  check-format [] acc = stopped (reverse acc []) [] final-punctuation
  check-format ("." ∷ []) acc = explain statement-end (reverse acc [])
  check-format ("?" ∷ []) acc = explain question-end (reverse acc [])
  check-format ("!" ∷ []) acc = explain exclamation-end (reverse acc [])
  check-format ("\"" ∷ []) acc = explain (quoted-end straight-quotes) (reverse acc [])
  check-format ("”" ∷ []) acc = explain (quoted-end curly-quotes) (reverse acc [])
  check-format rest@("" ∷ _) acc = stopped (reverse acc []) rest single-space
  check-format (w ∷ ws) acc = check-format ws (w ∷ acc)

  -- An opener without a final quotation mark is diagnosed before
  -- trying the ordinary (unquoted) complement grammar.
  check-end : List String → QuoteStyle → List String → Diagnostic
  check-end input style [] = stopped input [] quote-close
  check-end input style (w ∷ []) with primStringEquality w (closing style)
  ... | true = check-format input []
  ... | false = stopped input [] quote-close
  check-end input style (_ ∷ rest) = check-end input style rest

  check-quotes : List String → List String → Diagnostic
  check-quotes input [] = check-format input []
  check-quotes input ("\"" ∷ rest) = check-end input straight-quotes rest
  check-quotes input ("“" ∷ rest) = check-end input curly-quotes rest
  check-quotes input (_ ∷ rest) = check-quotes input rest

  syntax-error : List String → Diagnostic
  syntax-error [] = stopped [] [] subject-np
  syntax-error input@(w ∷ _) with primStringEquality (capitalize w) w
  ... | true = check-quotes input input
  ... | false = stopped [] input initial-capital

  known : List String → Bool
  known [] = true
  known (w ∷ ws) with matches (matches (matches (primStringEquality (lower w)))) vocabulary
  ... | true = known ws
  ... | false = false

  diagnose : List String → List String → ParseResult
  diagnose input [] = rejected (syntax-error input)
  diagnose input ("!" ∷ ws) = diagnose input ws
  diagnose input ("?" ∷ ws) = diagnose input ws
  diagnose input ("." ∷ ws) = diagnose input ws
  diagnose input ("\"" ∷ ws) = diagnose input ws
  diagnose input ("“" ∷ ws) = diagnose input ws
  diagnose input ("”" ∷ ws) = diagnose input ws
  diagnose input ("," ∷ ws) = diagnose input ws
  diagnose input ("" ∷ ws) = diagnose input ws
  diagnose input (w ∷ ws) with known (word-parts w [])
  ... | true = diagnose input ws
  ... | false = unknown-word w

  result : List String → List Analysis → ParseResult
  result input [] = diagnose input input
  result input (a ∷ as) = analyses (map retain (a ∷ as))
    where
    retain : Analysis → Analysis
    retain (written s f _) = written s f (spelling input s f)

parse : String → ParseResult
parse s = result input (Sentences.sentences Analysis ignore (λ x → x ∷ []) (prepare input) [])
  where input = words-of s
