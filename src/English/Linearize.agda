{-# OPTIONS --safe #-}
module English.Linearize where

open import Agda.Builtin.Char using (primToUpper)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
  renaming (primStringAppend to infixr 5 _++_)
open import English.Morphology
open import English.Syntax

-- Only the outer VP constructor determines support. Selection is independent.
data SimpleVP : VP referential closed → Set where
  instance
    simple-unary : ∀ {v} → SimpleVP (unary v)
    simple-transitive : ∀ {v y} → SimpleVP (transitive v y)

data DeclarativeForm : Sentence → Set where
  present-affirmative : ∀ {x v} → {{_ : SimpleVP v}} → DeclarativeForm (simple x v)

private
  capitalize : String → String
  capitalize word with primStringToList word
  ... | [] = word
  ... | c ∷ cs = primStringFromList (primToUpper c ∷ cs)

  predicate : Agreement → (v : VP referential closed) → SimpleVP v → String
  predicate a (unary v) simple-unary = unary-present a v
  predicate a (transitive v y) simple-transitive =
    binary-present a v ++ " " ++ np-form accusative y

subject-form : NP referential → String
subject-form x = capitalize (np-form nominative x)

linearize : (s : Sentence) → DeclarativeForm s → String
linearize (simple x v) (present-affirmative {{shape}}) =
  subject-form x ++ " " ++ predicate (agreement x) v shape ++ "."
