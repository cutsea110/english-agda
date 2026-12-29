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

  predicate : NP referential → List String → List Analysis
  predicate x input =
    choose unary-lexicon (unary-present (agreement x)) input
      (λ v → finish (analysis (simple x (unary v)) present-affirmative)) ++
    choose binary-lexicon (binary-present (agreement x)) input
      (λ v rest → choose nominals (np-form accusative) rest
        (λ y → finish (analysis (simple x (transitive v y)) present-affirmative)))

  -- Diagnose unknown words independently of case, position and agreement.
  lower : String → String
  lower w = primStringFromList (map primToLower (primStringToList w))

  predicates : NP referential → List String
  predicates x = map (unary-present (agreement x)) unary-lexicon ++
                 map (binary-present (agreement x)) binary-lexicon

  vocabulary : List String
  vocabulary = map lower (concatMap tokens
    (map (np-form nominative) nominals ++ map (np-form accusative) nominals ++
     concatMap predicates nominals))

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

  parse-tokens : List String → ParseResult
  parse-tokens input with choose nominals subject-form input predicate
  ... | [] = diagnose input
  ... | a ∷ as = analyses (a ∷ as)

parse : String → ParseResult
parse s = parse-tokens (tokens s)
