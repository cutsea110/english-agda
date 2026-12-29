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
  split ('.' ∷ cs) = [] ∷ ('.' ∷ []) ∷ split cs
  split ('?' ∷ cs) = [] ∷ ('?' ∷ []) ∷ split cs
  split (c ∷ cs) with split cs
  ... | [] = (c ∷ []) ∷ []
  ... | w ∷ ws = (c ∷ w) ∷ ws

  tokens : String → List String
  tokens s = map primStringFromList (split (primStringToList s))

  -- Continue with the unconsumed tokens for every matching lexical entry.
  consume : List String → List String → (List String → List Analysis) → List Analysis
  consume [] input next = next input
  consume (_ ∷ _) [] next = []
  consume (w ∷ ws) (x ∷ xs) next with primStringEquality w x
  ... | false = []
  ... | true = consume ws xs next

  choose : ∀ {A : Set} → List A → (A → String) → List String →
           (A → List String → List Analysis) → List Analysis
  choose entries spell input next =
    concatMap (λ x → consume (tokens (spell x)) input (next x)) entries

  determined : ∀ {c n} → Determiner c n → List (NP referential)
  determined {c} d = concatMap (λ m → map (common d m) (nouns c))
                               (plain ∷ map modified adjectives)

  nominals : List (NP referential)
  nominals = atomic-nominals ++
    determined (thisD {count}) ++ determined (theD {count}) ++ determined aD ++
    determined theseD ++ determined thePluralD ++ determined barePlural ++
    determined (thisD {mass}) ++ determined (theD {mass}) ++ determined bareMass

  binaries : List Binary
  binaries = binary-lexicon ++ map transfer (transfers alternating) ++
             map transfer (transfers to-only)

  object : List String → (NP referential → List String → List Analysis) → List Analysis
  object [] _ = []
  object input next = choose nominals (np-form accusative) input next

  modals : List Modal
  modals = canM ∷ willM ∷ mayM ∷ []

  aspects : List Aspect
  aspects = simple-aspect ∷ progressive ∷ perfect ∷ perfect-progressive ∷ []

  inflections : List Inflection
  inflections = concatMap (λ t →
    concatMap (λ p →
      concatMap (λ m → map (infl t p m) aspects)
        (no-modal ∷ map with-modal modals))
      (positive ∷ negative ∷ []))
    (present ∷ past ∷ [])

  -- The subject kind is fixed on entry. The VP reports its residual gap
  -- to its parent, which can propagate it, bind it or require a closed VP.
  Next : Set
  Next = List String → List Analysis

  FinishVP : SubjectKind → Set
  FinishVP k = ∀ {g} → VP k g → Next

  Reader : Set
  Reader = (k : SubjectKind) → Tense → Agreement → Head → VerbForm →
           List String → FinishVP k → List Analysis

  FinishClause : Set
  FinishClause = ∀ {k} → NP k → Inflection → VP k closed → Next

  closed-only : ∀ {k} → (VP k closed → Next) → FinishVP k
  closed-only next {closed} v = next v
  closed-only next {direct-object} v = λ _ → []
  closed-only next {prep-object} v = λ _ → []

  tough-gap : ToughAdjective → FinishVP referential → FinishVP referential
  tough-gap c next {closed} v = λ _ → []
  tough-gap c next {direct-object} v = next (be-tough c direct v)
  tough-gap c next {prep-object} v = next (be-tough c prep v)

  -- Allow both high and low attachments. Each further modifier consumes
  -- three tokens, independently of the depth of clause embedding.
  attach : ∀ {k} → FinishVP k → FinishVP k
  attach next v ("in" ∷ "this" ∷ "class" ∷ rest) =
    next v ("in" ∷ "this" ∷ "class" ∷ rest) ++ attach next (in-class v) rest
  attach next v rest = next v rest

  -- Expletives occur in subject and raised-object positions, but cannot
  -- serve as ordinary objects or controllers.
  argument : (∀ {k} → NP k → String) → List String → (∀ {k} → NP k → Next) → List Analysis
  argument spell input next =
    choose nominals spell input next ++
    consume (tokens (spell it)) input (next it) ++
    consume (tokens (spell there)) input (next there)

  heads : List Head
  heads = lexical ∷ linking ∷ passive-head ∷ []

  match-group : ∀ {k} → Reader → Mood → List String → NP k → List String →
                FinishClause → Inflection → Head → List Analysis
  match-group read m front x rest next i h with verb-layout m i h (agreement x)
  ... | layout before after f = consume before front λ where
    [] → consume after rest λ tail →
      read _ (Inflection.tense i) (agreement x) h f tail (closed-only (next x i))
    (_ ∷ _) → []

  -- Only a root question has a fronted finite verb. Embedded declaratives
  -- use the same agreement and chain search, with an uncapitalized subject.
  finite-clause : Reader → Mood → List String → (∀ {k} → NP k → String) →
                  List String → FinishClause → List Analysis
  finite-clause read m front spell input next =
    argument spell input λ x rest →
      concatMap (λ i → concatMap (match-group read m front x rest next i) heads) inflections

  nonfinite : Reader → Nonfinite → (k : SubjectKind) → List String → FinishVP k → List Analysis
  nonfinite read form k input next = concatMap match heads
    where
    match : Head → List Analysis
    match h with nonfinite-group form h
    ... | group words f = consume words input λ tail →
      read k present (agr third singular) h f tail next

  to-vp : Reader → (k : SubjectKind) → List String → (Aspect → FinishVP k) → List Analysis
  to-vp read k input next = consume ("to" ∷ []) input λ rest →
    concatMap (λ a → nonfinite read (infinitive a) k rest (next a)) aspects

  simple-to : Reader → List String → FinishVP referential → List Analysis
  simple-to read input next = consume ("to" ∷ []) input λ rest →
    nonfinite read (infinitive simple-aspect) referential rest next

  module _ (read : Reader) (t : Tense) (a : Agreement) (f : VerbForm)
           (next : FinishVP referential) where
    second-object : ∀ {d} → Transfer d → NP referential → Next
    second-object {alternating} v y rest = object rest (λ z → next (double-object v y z))
    second-object {to-only} _ _ _ = []

    recipient-phrase : Binary → NP referential → Next
    recipient-phrase (transfer v) y rest =
      consume ("to" ∷ []) rest (λ tail → object tail (λ z → next (to-dative v y z))) ++
      second-object v y rest
    recipient-phrase _ _ _ = []

    control : List SubjectController → Next
    control entries input = choose entries (complement-form t a f) input
      (λ c rest → to-vp read referential rest (λ b v → next (control-s-with c b v)))

    complements : Next
    complements input =
      choose that-verbs (complement-form t a f) input
        (λ c rest → consume ("that" ∷ []) rest λ tail →
          finite-clause read declarative [] (np-form nominative) tail
            (λ y i v → next (that-clause c y i v))) ++
      choose gerund-verbs (complement-form t a f) input
        (λ c rest → concatMap (λ b → nonfinite read (gerundive b) referential rest
          (closed-only (λ v → next (gerund-clause c b v)))) (simple-ing ∷ perfect-ing ∷ [])) ++
      control control-verbs input ++
      choose object-raisers (object-raiser-form t a f) input
        (λ r rest → argument (np-form accusative) rest λ y tail →
          to-vp read _ tail (λ b v → next (raise-o-with r y b v))) ++
      choose object-controllers (object-controller-form t a f) input
        (λ c rest → object rest λ y tail →
          to-vp read referential tail (λ b v → next (control-o-with c y b v)))

    predicate : Head → Next
    predicate lexical input =
      choose intransitives (unary-form t a f) input (λ v → next (unary v)) ++
      choose binaries (binary-form t a f) input
        (λ v rest → next (object-gap v) rest ++ object rest (λ y tail →
          next (transitive v y) tail ++ recipient-phrase v y tail)) ++
      choose prep-verbs (prep-form t a f) input (λ v rest →
        next (prep-gap v) rest ++ object rest (λ y → next (with-prep v y))) ++
      choose object-predicators (predicator-form t a f) input
        (λ v rest → object rest (λ y tail → choose adjectives adjective-form tail
          (λ c → next (object-predicate v y c)))) ++
      complements input
    predicate linking input =
      choose adjectives adjective-form input (λ c → next (copular c)) ++
      choose fixed-complements (unary-form t a f) input (λ v → next (unary v)) ++
      control control-adjectives input ++
      choose tough-adjectives tough-form input (λ c rest → simple-to read rest (tough-gap c next)) ++
      consume ("too" ∷ []) input (λ rest → choose gradables gradable-form rest
        (λ c tail → simple-to read tail (λ v → next (be-degree c v))))
    predicate passive-head input =
      choose binaries (binary-form t a f) input (λ v rest →
        next (passive v) rest ++
        consume ("by" ∷ []) rest (λ tail → object tail (λ y → next (passive-by v y)))) ++
      consume ("admitted" ∷ "to" ∷ []) input (λ rest →
        next admitted-to-gap rest ++ object rest (λ y → next (admitted-to y)))

  local-vp : Reader → Reader
  local-vp read referential t a h f input next = predicate read t a f next h input
  local-vp read weather t a lexical f input next = consume (rain-form t a f ∷ []) input (next rain)
  local-vp read existential t a linking f input next =
    consume ("a" ∷ "problem" ∷ []) input (next be-a-problem)
  local-vp _ _ _ _ _ _ _ _ = []

  raising : Reader → Reader
  raising read k t a h f input next = choose (entries h) (raiser-form t a f) input
    (λ r rest → to-vp read k rest (λ b v → next (raise-s-with r b v)))
    where
    entries : Head → List SubjectRaiser
    entries lexical = raising-verbs
    entries linking = raising-adjectives
    entries passive-head = []

  -- Every recursive embedding consumes at least one word of its own.
  -- The input length therefore bounds depth without a fixed cutoff.
  length : List String → Nat
  length [] = zero
  length (_ ∷ ws) = suc (length ws)

  read-vp : Nat → Reader
  read-vp zero _ _ _ _ _ _ _ = []
  read-vp (suc n) k t a h f input next =
    local-vp (read-vp n) k t a h f input (attach next) ++
    raising (read-vp n) k t a h f input (attach next)

  complete : Mood → FinishClause
  complete m x i v [] = analysis (simple x v) (utter m (clause i)) ∷ []
  complete _ _ _ _ (_ ∷ _) = []

  candidates : Mood → List String → List Analysis
  candidates declarative input =
    finite-clause (read-vp (length input)) declarative [] (subject-form declarative)
      input (complete declarative)
  candidates interrogative [] = []
  candidates interrogative (aux ∷ input) =
    finite-clause (read-vp (length input)) interrogative (aux ∷ []) (subject-form interrogative)
      input (complete interrogative)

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
     map (complement-form t a f) (control-verbs ++ control-adjectives) ++
     map (object-raiser-form t a f) object-raisers ++
     map (object-controller-form t a f) object-controllers ++
     map (unary-form t a f) (intransitives ++ fixed-complements) ++
     map (binary-form t a f) binaries ++ map (predicator-form t a f) object-predicators)

  finite-forms : Tense → List String
  finite-forms t = map (modal-form t) modals ++ concatMap
    (λ a → aux-form t a support ∷ verb-forms t a finite)
    (agr first singular ∷ agr third singular ∷ agr third plural ∷ [])

  vocabulary : List String
  vocabulary = map lower (concatMap tokens
    ("to" ∷ "by" ∷ "not" ∷ "cannot" ∷ "that" ∷ "too" ∷ "there" ∷ "admitted" ∷ "in this class" ∷
      (map tough-form tough-adjectives ++ map gradable-form gradables ++
       map (np-form nominative) nominals ++ map (np-form accusative) atomic-nominals ++
       finite-forms present ++ finite-forms past ++
       concatMap (verb-forms present (agr third singular)) (bare ∷ ing ∷ participle ∷ []))))

  member : String → List String → Bool
  member w [] = false
  member w (x ∷ xs) with primStringEquality w x
  ... | true = true
  ... | false = member w xs

  diagnose : List String → ParseResult
  diagnose [] = analyses []
  diagnose ("?" ∷ ws) = diagnose ws
  diagnose ("." ∷ ws) = diagnose ws
  diagnose ("" ∷ ws) = diagnose ws
  diagnose (w ∷ ws) with member (lower w) vocabulary
  ... | true = diagnose ws
  ... | false = unknown-word w

  result : List String → List Analysis → ParseResult
  result input [] = diagnose input
  result _ (a ∷ as) = analyses (a ∷ as)

parse : String → ParseResult
parse s = result input (sentences input [])
  where input = tokens s
