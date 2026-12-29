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
    form : DeclarativeForm tree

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

  -- Keep the final period as a token. Extra spaces leave empty tokens.
  split : List Char → List (List Char)
  split [] = []
  split (' ' ∷ cs) = [] ∷ split cs
  split ('.' ∷ cs) = [] ∷ ('.' ∷ []) ∷ split cs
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

  finish : Analysis → List String → List Analysis
  finish a ("." ∷ []) = a ∷ []
  finish a _ = []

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

  module _ (x : NP referential) (t : Tense) where
    complete : (v : VP referential closed) → {{_ : SimpleVP v}} → List String → List Analysis
    complete v = finish (analysis (simple x v) (affirmative t))

    -- The lexical frame determines whether a second NP can follow the first.
    second-object : ∀ {f} → Transfer f → NP referential → List String → List Analysis
    second-object {alternating} v y rest = object rest (λ z → complete (double-object v y z))
    second-object {to-only} _ _ _ = []

    recipient-phrase : Binary → NP referential → List String → List Analysis
    recipient-phrase (transfer v) y rest =
      consume ("to" ∷ []) rest (λ tail → object tail (λ z → complete (to-dative v y z))) ++
      second-object v y rest
    recipient-phrase _ _ _ = []

    predicate : List String → List Analysis
    predicate input =
      choose unary-lexicon (unary-form t (agreement x)) input
        (λ v → complete (unary v)) ++
      consume (tokens (be-form t (agreement x))) input
        (λ rest → choose adjectives adjective-form rest (λ c → complete (copular c))) ++
      choose binaries (binary-form t (agreement x)) input
        (λ v rest → object rest (λ y tail →
          complete (transitive v y) tail ++ recipient-phrase v y tail)) ++
      choose object-predicators (predicator-form t (agreement x)) input
        (λ v rest → object rest (λ y tail → choose adjectives adjective-form tail
          (λ c → complete (object-predicate v y c))))

  clause : NP referential → List String → List Analysis
  clause x rest = predicate x present rest ++ predicate x past rest

  -- Diagnose unknown words independently of case, position and agreement.
  lower : String → String
  lower w = primStringFromList (map primToLower (primStringToList w))

  predicates : Tense → Agreement → List String
  predicates t a = be-form t a ∷
    (map (unary-form t a) unary-lexicon ++ map (binary-form t a) binaries ++
     map (predicator-form t a) object-predicators)

  vocabulary : List String
  vocabulary = map lower (concatMap tokens
    ("to" ∷ (map (np-form nominative) nominals ++ map (np-form accusative) atomic-nominals ++
             concatMap (λ x → predicates present (agreement x) ++ predicates past (agreement x))
                       atomic-nominals)))

  member : String → List String → Bool
  member w [] = false
  member w (x ∷ xs) with primStringEquality w x
  ... | true = true
  ... | false = member w xs

  diagnose : List String → ParseResult
  diagnose [] = analyses []
  diagnose ("." ∷ ws) = diagnose ws
  diagnose ("" ∷ ws) = diagnose ws
  diagnose (w ∷ ws) with member (lower w) vocabulary
  ... | true = diagnose ws
  ... | false = unknown-word w

  result : List String → List Analysis → ParseResult
  result input [] = diagnose input
  result _ (a ∷ as) = analyses (a ∷ as)

parse : String → ParseResult
parse s = result input (choose nominals subject-form input clause)
  where input = tokens s
