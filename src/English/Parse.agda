{-# OPTIONS --safe #-}
module English.Parse where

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
  object = choose nominals (np-form accusative)

  modals : List Modal
  modals = canM ∷ willM ∷ mayM ∷ []

  inflections : List Inflection
  inflections = concatMap (λ t →
    concatMap (λ p →
      concatMap (λ m → map (infl t p m)
        (simple-aspect ∷ progressive ∷ perfect ∷ perfect-progressive ∷ []))
        (no-modal ∷ map with-modal modals))
      (positive ∷ negative ∷ []))
    (present ∷ past ∷ [])

  module _ (x : NP referential) (m : Mood) (i : Inflection) where
    t = Inflection.tense i
    a = agreement x

    complete : (v : VP referential closed) → {{_ : SimpleVP v}} → List String → List Analysis
    complete v [] = analysis (simple x v) (utter m (clause i)) ∷ []
    complete v (_ ∷ _) = []

    -- The lexical frame determines whether a second NP can follow the first.
    second-object : ∀ {f} → Transfer f → NP referential → List String → List Analysis
    second-object {alternating} v y rest = object rest (λ z → complete (double-object v y z))
    second-object {to-only} _ _ _ = []

    recipient-phrase : Binary → NP referential → List String → List Analysis
    recipient-phrase (transfer v) y rest =
      consume ("to" ∷ []) rest (λ tail → object tail (λ z → complete (to-dative v y z))) ++
      second-object v y rest
    recipient-phrase _ _ _ = []

    predicate : Head → VerbForm → List String → List Analysis
    predicate lexical f input =
      choose intransitives (unary-form t a f) input (λ v → complete (unary v)) ++
      choose binaries (binary-form t a f) input
        (λ v rest → object rest (λ y tail →
          complete (transitive v y) tail ++ recipient-phrase v y tail)) ++
      choose object-predicators (predicator-form t a f) input
        (λ v rest → object rest (λ y tail → choose adjectives adjective-form tail
          (λ c → complete (object-predicate v y c))))
    predicate linking f input =
      choose adjectives adjective-form input (λ c → complete (copular c)) ++
      choose fixed-complements (unary-form t a f) input (λ v → complete (unary v))
    predicate passive-head f input =
      choose binaries (binary-form t a f) input (λ v rest →
        complete (passive v) rest ++
        consume ("by" ∷ []) rest (λ tail → object tail (λ y → complete (passive-by v y))))

    match-group : List String → List String → Head → List Analysis
    match-group front rest h with verb-layout m i h a
    ... | layout before after f = consume before front λ where
      [] → consume after rest (predicate h f)
      (_ ∷ _) → []

  after-subject : Mood → List String → NP referential → List String → List Analysis
  after-subject m front x rest = concatMap
    (λ i → concatMap (match-group x m i front rest) (lexical ∷ linking ∷ passive-head ∷ []))
    inflections

  -- Pass the inverted finite word separately. Agreement is checked once
  -- the following nominative subject has been identified.
  candidates : Mood → List String → List Analysis
  candidates declarative input =
    choose nominals (subject-form declarative) input (after-subject declarative [])
  candidates interrogative [] = []
  candidates interrogative (aux ∷ input) =
    choose nominals (subject-form interrogative) input (after-subject interrogative (aux ∷ []))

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
    (map (unary-form t a f) (intransitives ++ fixed-complements) ++
     map (binary-form t a f) binaries ++ map (predicator-form t a f) object-predicators)

  finite-forms : Tense → List String
  finite-forms t = map (modal-form t) modals ++ concatMap
    (λ a → aux-form t a support ∷ verb-forms t a finite)
    (agr first singular ∷ agr third singular ∷ agr third plural ∷ [])

  vocabulary : List String
  vocabulary = map lower (concatMap tokens
    ("to" ∷ "by" ∷ "not" ∷ "cannot" ∷
      (map (np-form nominative) nominals ++ map (np-form accusative) atomic-nominals ++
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
