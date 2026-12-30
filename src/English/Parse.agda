{-# OPTIONS --safe #-}
module English.Parse where

open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Char using (Char; primToLower)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList; primStringEquality)
open import English.Syntax
open import English.Morphology
open import English.Linearize

record Analysis : Set where
  constructor analysis
  field
    tree : Sentence
    form : ClauseForm tree

data ParseResult : Set where
  analyses : List Analysis → ParseResult
  unknown-word : String → ParseResult

private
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

  -- Keep the final punctuation as a token. Extra spaces leave empty tokens.
  split : List Char → List (List Char)
  split [] = []
  split (' ' ∷ cs) = [] ∷ split cs
  split (',' ∷ ' ' ∷ cs) = [] ∷ (',' ∷ []) ∷ split cs
  split ('.' ∷ cs) = [] ∷ ('.' ∷ []) ∷ split cs
  split ('?' ∷ cs) = [] ∷ ('?' ∷ []) ∷ split cs
  split (c ∷ cs) with split cs
  ... | [] = (c ∷ []) ∷ []
  ... | w ∷ ws = (c ∷ w) ∷ ws

  tokens : String → List String
  tokens s = map primStringFromList (split (primStringToList s))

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

  determined : ∀ {c n} → Determiner c n → List (NP referential)
  determined {c} d = concatMap (λ m → map (common d m) (nouns c))
                               (plain ∷ map modified adjectives)

  nominals : List (NP referential)
  nominals = atomic-nominals ++
    determined (thisD {count}) ++ determined (thatD {count}) ++ determined (theD {count}) ++
    determined aD ++ determined everyD ++
    determined theseD ++ determined thoseD ++ determined thePluralD ++ determined barePlural ++
    determined (thisD {mass}) ++ determined (thatD {mass}) ++ determined (theD {mass}) ++ determined bareMass

  binaries : List Binary
  binaries = binary-lexicon ++ map transfer (transfers alternating) ++
             map transfer (transfers to-only)

  modals : List Modal
  modals = canM ∷ willM ∷ mayM ∷ []

  aspects : List Aspect
  aspects = simple-aspect ∷ progressive ∷ perfect ∷ perfect-progressive ∷ []

  connectors : List Connector
  connectors = map coordinate coordinators ++ map subordinate subordinators

  polar-markers : List PolarMarker
  polar-markers = whether ∷ ifQ ∷ []

  wh-phrases : List WhPhrase
  wh-phrases = who ∷ what ∷ concatMap (λ n → concatMap (λ m → map (which n m) (nouns count))
    (plain ∷ map modified adjectives)) (singular ∷ plural ∷ [])

  inflections : List Inflection
  inflections = concatMap (λ t →
    concatMap (λ p →
      concatMap (λ m → map (infl t p m) aspects)
        (no-modal ∷ map with-modal modals))
      (positive ∷ negative ∷ []))
    (present ∷ past ∷ [])

  length : List String → Nat
  length [] = zero
  length (_ ∷ ws) = suc (length ws)

module Search (Result : Set) where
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
      np : (NP referential → String) → List String → FinishNP → List Result
  open Grammar

  object : Grammar → List String → FinishNP → List Result
  object read = np read (np-form accusative)

  closed-only : ∀ {k} → (VP k closed → Next) → FinishVP k
  closed-only next {closed} v = next v
  closed-only next {direct-object} v = λ _ → []
  closed-only next {prep-object} v = λ _ → []

  open-only : ∀ {k} → (∀ {g} → NonSubject g → VP k g → Next) → FinishVP k
  open-only next {closed} v = λ _ → []
  open-only next {direct-object} v = next direct v
  open-only next {prep-object} v = next prep v

  -- Offer the unmodified VP first. Each further modifier consumes at
  -- least one word. Its NP is parsed by the smaller grammar.
  modifiers : ∀ {k} → Grammar → Nat → FinishVP k → FinishVP k
  modifiers read zero next v rest = next v rest
  modifiers read (suc n) next v rest =
    next v rest ++
    choose adverbs adverb-form rest (λ a → more (manner v a)) ++
    consume ("in" ∷ "this" ∷ "class" ∷ []) rest (more (in-class v)) ++
    consume ("with" ∷ []) rest (λ tail → object read tail (λ y → more (with-instrument v y)))
    where more = modifiers read n next

  attach : ∀ {k} → Grammar → FinishVP k → FinishVP k
  attach read next v rest = modifiers read (length rest) next v rest

  -- Expletives can occupy subject and raised-object positions.
  argument : Grammar → (∀ {k} → NP k → String) → List String → (∀ {k} → NP k → Next) → List Result
  argument read spell input next =
    np read spell input next ++
    consume (tokens (spell it)) input (next it) ++
    consume (tokens (spell there)) input (next there)

  heads : List Head
  heads = lexical ∷ linking ∷ passive-head ∷ []

  -- Separate the finite predicate from the decision to pronounce a subject.
  finite-at : ∀ {k} → Grammar → (Inflection → Head → Agreement → Layout) → Concord →
              List String → List String → Inflection → FinishVP k → List Result
  finite-at {k} read order a front rest i next = concatMap match heads
    where
    match : Head → List Result
    match h with order i h (verb-agr a)
    ... | layout before after f = consume before front λ where
      [] → consume after rest λ tail →
        vp read k (Inflection.tense i) a h f tail next
      (_ ∷ _) → []

  finite-vp : ∀ {k} → Grammar → (Inflection → Head → Agreement → Layout) → Concord →
              List String → List String → (Inflection → FinishVP k) → List Result
  finite-vp read order a front rest next =
    concatMap (λ i → finite-at read order a front rest i (next i)) inflections

  finite-clause : Grammar → Mood → List String → (∀ {k} → NP k → String) →
                  List String → FinishClause → List Result
  finite-clause read m front spell input next =
    argument read spell input λ x rest →
      finite-vp read (verb-layout m) (subject-concord x) front rest (next x)

  -- A subject dependency has no overt NP in the clause and no VP gap.
  -- A non-subject dependency needs both an overt subject and a gap.
  dependency : Grammar → Mood → Concord → List String →
               (Inflection → Dependency → Next) → List Result
  dependency read m a input next =
    finite-vp read (body-layout declarative) a [] input
      (λ i → closed-only (λ v → next i (subject-site v))) ++ with-subject m input
    where
    overt : List String → List String → List Result
    overt front rest = argument read (np-form nominative) rest λ x tail →
      finite-vp read (body-layout m) (subject-concord x) front tail
        (λ i → open-only (λ e v → next i (object-site e x v)))

    with-subject : Mood → List String → List Result
    with-subject declarative rest = overt [] rest
    with-subject interrogative [] = []
    with-subject interrogative (aux ∷ rest) = overt (aux ∷ []) rest

  -- Pass on the unmodified NP as well. In particular, a following
  -- with-phrase may belong to the VP instead.
  read-np : Grammar → (NP referential → String) → List String → FinishNP → List Result
  read-np read spell [] next = []
  read-np read spell input next = choose nominals spell input extend
    where
    extend : FinishNP
    extend x@(common d m n) ("that" ∷ rest) =
      next x ("that" ∷ rest) ++ dependency read declarative (subject-concord x) rest
        (λ i dep → next (relative d m n i dep))
    extend x@(common d m n) ("with" ∷ rest) =
      next x ("with" ∷ rest) ++ object read rest (λ y → next (with-noun d m n y))
    extend x rest = next x rest

  nonfinite : Grammar → Concord → Nonfinite → (k : SubjectKind) → List String → FinishVP k → List Result
  nonfinite read b form k input next = concatMap match heads
    where
    match : Head → List Result
    match h with nonfinite-group form h
    ... | group words f = consume words input λ tail →
      vp read k present b h f tail next

  to-vp : Grammar → Concord → (k : SubjectKind) → List String → (Aspect → FinishVP k) → List Result
  to-vp read b k input next = consume ("to" ∷ []) input λ rest →
    concatMap (λ a → nonfinite read b (infinitive a) k rest (next a)) aspects

  simple-to : Grammar → Concord → List String → FinishVP referential → List Result
  simple-to read b input next = consume ("to" ∷ []) input λ rest →
    nonfinite read b (infinitive simple-aspect) referential rest next

  module _ (read : Grammar) (t : Tense) (binder : Concord) (f : VerbForm)
           (next : FinishVP referential) where
    private
      a : Agreement
      a = verb-agr binder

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
      (λ c rest → to-vp read binder referential rest (λ b v → next (control-s-with c b v)))

    -- Keep the wh dependency local. A yes/no complement must already
    -- have all its arguments when the outer VP is built.
    indirect : ComplementPredicate finite-question → Next
    indirect c input =
      choose polar-markers marker-form input (λ m rest →
        finite-clause read declarative [] (np-form nominative) rest
          (λ y i → closed-only (λ v → next (polar-clause c m y i v)))) ++
      choose wh-phrases wh-form input (λ w rest →
        dependency read declarative (wh-concord w) rest
          (λ i d → next (wh-clause c w i d)))

    complements : Next
    complements input =
      choose that-verbs (complement-form t a f) input
        (λ c rest → consume ("that" ∷ []) rest λ tail →
          finite-clause read declarative [] (np-form nominative) tail
            (λ y i v → next (that-clause c y i v))) ++
      choose question-verbs (complement-form t a f) input indirect ++
      choose gerund-verbs (complement-form t a f) input
        (λ c rest → concatMap (λ b → nonfinite read binder (gerundive b) referential rest
          (λ v → next (gerund-clause c b v))) (simple-ing ∷ perfect-ing ∷ [])) ++
      control control-verbs input ++
      choose object-raisers (object-raiser-form t a f) input
        (λ r rest → argument read (np-form accusative) rest λ y tail →
          to-vp read (subject-concord y) _ tail (λ b v → next (raise-o-with r y b v))) ++
      choose object-controllers (object-controller-form t a f) input
        (λ c rest → object read rest λ y tail →
          to-vp read (subject-concord y) referential tail (λ b v → next (control-o-with c y b v)))

    predicate : Head → Next
    predicate lexical input =
      choose intransitives (unary-form t a f) input (λ v → next (unary v)) ++
      choose binaries (binary-form t a f) input
        (λ v rest → next (object-gap v) rest ++
          consume (self-form binder ∷ []) rest (next (reflexive v)) ++
          object read rest (λ y tail →
            next (transitive v y) tail ++ recipient-phrase v y tail)) ++
      choose prep-verbs (prep-form t a f) input (λ v rest →
        next (prep-gap v) rest ++ object read rest (λ y → next (with-prep v y))) ++
      choose (object-predicators adjective-C) (predicator-form t a f) input
        (λ v rest → object read rest (λ y tail → choose adjectives adjective-form tail
          (λ c → next (object-predicate v y c)))) ++
      choose (object-predicators noun-C) (predicator-form t a f) input
        (λ v rest → object read rest (λ y tail → object read tail
          (λ z → next (object-nominal v y z)))) ++
      complements input
    predicate linking input =
      choose adjectives adjective-form input (λ c → next (copular c)) ++
      object read input (λ y → next (copular-np y)) ++
      concatMap (λ c → choose adjectives (comparison-form c) input
        (λ adj rest → object read rest (λ y → next (compare-to c adj y)))) comparisons ++
      choose fixed-complements (unary-form t a f) input (λ v → next (unary v)) ++
      control control-adjectives input ++
      choose tough-adjectives tough-form input (λ c rest → simple-to read generic rest (open-only (λ e v → next (be-tough c e v)))) ++
      -- Only the closed reading can consume a local reflexive.
      consume ("too" ∷ []) input (λ rest → choose gradables gradable-form rest
        (λ c tail → simple-to read binder tail (λ v → next (be-degree c v))))
    predicate passive-head input =
      choose binaries (binary-form t a f) input (λ v rest →
        next (passive v) rest ++
        consume ("by" ∷ []) rest (λ tail → object read tail (λ y → next (passive-by v y)))) ++
      consume ("admitted" ∷ "to" ∷ []) input (λ rest →
        next admitted-to-gap rest ++ object read rest (λ y → next (admitted-to y)))

  local-vp : Grammar → ReadVP
  local-vp read referential t a h f input next = predicate read t a f next h input
  local-vp read weather t a lexical f input next = consume (rain-form t (verb-agr a) f ∷ []) input (next rain)
  local-vp read existential t a linking f input next =
    consume ("a" ∷ "problem" ∷ []) input (next be-a-problem)
  local-vp _ _ _ _ _ _ _ _ = []

  raising : Grammar → ReadVP
  raising read k t a h f input next = choose (entries h) (raiser-form t (verb-agr a) f) input
    (λ r rest → to-vp read a k rest (λ b v → next (raise-s-with r b v)))
    where
    entries : Head → List SubjectRaiser
    entries lexical = raising-verbs
    entries linking = raising-adjectives
    entries passive-head = []

  read-vp : Grammar → ReadVP
  read-vp read k t a h f input next =
    local-vp read k t a h f input (attach read next) ++
    raising read k t a h f input (attach read next)

  -- A recursive call follows at least one word of the containing predicate
  -- or nominal. Siblings each receive the same remaining depth.
  readers : Nat → Grammar
  readers zero = grammar (λ _ _ _ _ _ _ _ → []) (λ _ _ _ → [])
  readers (suc n) = grammar (read-vp smaller) (read-np smaller)
    where smaller = readers n

-- A standalone nominative phrase has no initial capitalization or punctuation.
parse-np : String → List (NP referential)
parse-np s = Search.Grammar.np (Search.readers (NP referential) (length input)) (np-form nominative) input finish
  where
  input = tokens s
  finish : NP referential → List String → List (NP referential)
  finish x [] = x ∷ []
  finish x (_ ∷ _) = []

private
  open Search Analysis

  finish : (s : Sentence) → ClauseForm s → Next
  finish s form [] = analysis s form ∷ []
  finish _ _ (_ ∷ _) = []

  -- VP ellipsis supplies a new subject of the antecedent's required kind.
  subject-of-kind : Grammar → (k : SubjectKind) → List String → (NP k → Next) → List Analysis
  subject-of-kind read referential = Grammar.np read (np-form nominative)
  subject-of-kind read weather = choose (it ∷ []) (np-form nominative)
  subject-of-kind read existential = choose (there ∷ []) (np-form nominative)

  module _ (read : Grammar) {k : SubjectKind} (x : NP k) (v : VP k closed) where
    shared : Inflection → Connector → Next
    shared i@(infl t positive no-modal simple-aspect) (coordinate c) rest =
      finite-at read (body-layout declarative) (subject-concord x) [] rest i
        (closed-only (λ w → finish (linked x v (coordinate c) x i w) (share-subject t)))
    shared _ _ _ = []

    elided : Inflection → Connector → Next
    elided i@(infl t positive m a) (coordinate andC) rest =
      subject-of-kind read k rest λ y tail →
        consume (tokens (ellipsis-text (agreement y) i v)) tail
          (finish (linked x v (coordinate andC) y i v) (elide-vp t m a))
    elided _ _ _ = []

    following : Inflection → Connector → Next
    following i c rest =
      finite-clause read declarative [] (np-form nominative) rest
        (λ y j → closed-only (λ w → finish (linked x v c y j w) (connect i))) ++
      shared i c rest ++ elided i c rest

  complete : Grammar → Mood → FinishClause
  complete read interrogative x i = closed-only (λ v → finish (simple x v) (question (clause i)))
  complete read declarative x i = closed-only λ v rest →
    finish (simple x v) (statement (clause i)) rest ++
    choose connectors connector-form rest (following read x v i)

  preposed : Grammar → Next
  preposed read input =
    choose subordinators (λ c → capitalize (connector-form (subordinate c))) input λ c rest →
      finite-clause read declarative [] (np-form nominative) rest λ y j →
        closed-only λ w tail → consume ("," ∷ []) tail λ main-words →
          finite-clause read declarative [] (np-form nominative) main-words λ x i →
            closed-only λ v → finish (linked x v (subordinate c) y j w) (fronted i)

  wh-candidates : Grammar → List String → List Analysis
  wh-candidates read input = choose wh-phrases (λ w → capitalize (wh-form w)) input λ w rest →
    dependency read interrogative (wh-concord w) rest λ where
      i d [] → analysis (wh w d) (ask i) ∷ []
      i d (_ ∷ _) → []

  candidates : Mood → List String → List Analysis
  candidates declarative input =
    finite-clause read declarative [] (subject-form declarative)
      input (complete read declarative) ++ preposed read input
    where read = readers (length input)
  candidates interrogative [] = []
  candidates interrogative (aux ∷ input) =
    finite-clause read interrogative (aux ∷ []) (subject-form interrogative)
      input (complete read interrogative) ++ wh-candidates read (aux ∷ input)
    where read = readers (length input)

  reverse : List String → List String → List String
  reverse [] acc = acc
  reverse (w ∷ ws) acc = reverse ws (w ∷ acc)

  -- Separate the final punctuation before looking for a complete clause.
  sentences : List String → List String → List Analysis
  sentences [] _ = []
  sentences ("." ∷ []) rev = candidates declarative (reverse rev [])
  sentences ("?" ∷ []) rev = candidates interrogative (reverse rev [])
  sentences (w ∷ ws) rev = sentences ws (w ∷ rev)

  -- Diagnose unknown words independently of case, position and agreement.
  lower : String → String
  lower w = primStringFromList (map primToLower (primStringToList w))

  verb-forms : Tense → Agreement → VerbForm → List String
  verb-forms t a f = be-form t a f ∷ have-form t a f ∷
    rain-form t a f ∷
    (map (prep-form t a f) prep-verbs ++
     map (raiser-form t a f) (raising-verbs ++ raising-adjectives) ++
     map (complement-form t a f) that-verbs ++ map (complement-form t a f) gerund-verbs ++
     map (complement-form t a f) question-verbs ++
     map (complement-form t a f) (control-verbs ++ control-adjectives) ++
     map (object-raiser-form t a f) object-raisers ++
     map (object-controller-form t a f) object-controllers ++
     map (unary-form t a f) (intransitives ++ fixed-complements) ++
     map (binary-form t a f) binaries ++
     map (predicator-form t a f) (object-predicators adjective-C) ++
     map (predicator-form t a f) (object-predicators noun-C))

  finite-forms : Tense → List String
  finite-forms t = map (modal-form t) modals ++ concatMap
    (λ a → aux-form t a support ∷ verb-forms t a finite)
    (agr first singular ∷ agr third singular ∷ agr third plural ∷ [])

  -- Keep multi-word entries grouped. Flattening all inflected phrases
  -- makes a failed membership check exhaust the JS backend's stack.
  vocabulary : List (List String)
  vocabulary = map (λ phrase → map lower (tokens phrase))
    ("who" ∷ "what" ∷ "which" ∷ "to" ∷ "by" ∷ "not" ∷ "cannot" ∷ "that" ∷ "too" ∷ "there" ∷ "admitted" ∷ "in this class" ∷
      "with" ∷ (map marker-form polar-markers ++ map adverb-form adverbs ++ map connector-form connectors ++
       concatMap (λ c → map (comparison-form c) adjectives) comparisons ++
       map tough-form tough-adjectives ++ map gradable-form gradables ++
       map (np-form nominative) nominals ++ map (np-form accusative) atomic-nominals ++
       map (λ x → self-form (subject-concord x)) atomic-nominals ++
       finite-forms present ++ finite-forms past ++
       concatMap (verb-forms present (agr third singular)) (bare ∷ ing ∷ participle ∷ [])))

  matches : ∀ {A : Set} → (A → Bool) → List A → Bool
  matches p [] = false
  matches p (x ∷ xs) with p x
  ... | true = true
  ... | false = matches p xs

  diagnose : List String → ParseResult
  diagnose [] = analyses []
  diagnose ("?" ∷ ws) = diagnose ws
  diagnose ("." ∷ ws) = diagnose ws
  diagnose ("," ∷ ws) = diagnose ws
  diagnose ("" ∷ ws) = diagnose ws
  diagnose (w ∷ ws) with matches (matches (primStringEquality (lower w))) vocabulary
  ... | true = diagnose ws
  ... | false = unknown-word w

  result : List String → List Analysis → ParseResult
  result input [] = diagnose input
  result _ (a ∷ as) = analyses (a ∷ as)

parse : String → ParseResult
parse s = result input (sentences input [])
  where input = tokens s
