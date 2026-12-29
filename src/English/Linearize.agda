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
    simple-copular : ∀ {a} → SimpleVP (copular a)
    simple-transitive : ∀ {v y} → SimpleVP (transitive v y)
    simple-double : ∀ {v y z} → SimpleVP (double-object v y z)
    simple-dative : ∀ {f} {v : Transfer f} {z y} → SimpleVP (to-dative v z y)
    simple-object-predicate : ∀ {v y a} → SimpleVP (object-predicate v y a)

data DeclarativeForm : Sentence → Set where
  affirmative : ∀ {x v} → Tense → {{_ : SimpleVP v}} → DeclarativeForm (simple x v)

pattern present-affirmative = affirmative present
pattern past-affirmative = affirmative past

private
  capitalize : String → String
  capitalize word with primStringToList word
  ... | [] = word
  ... | c ∷ cs = primStringFromList (primToUpper c ∷ cs)

  predicate : Tense → Agreement → (v : VP referential closed) → SimpleVP v → String
  predicate t a (unary v) simple-unary = unary-form t a v
  predicate t a (copular c) simple-copular = be-form t a ++ " " ++ adjective-form c
  predicate t a (transitive v y) simple-transitive =
    binary-form t a v ++ " " ++ np-form accusative y
  predicate t a (double-object v y z) simple-double =
    transfer-form t a v ++ " " ++ np-form accusative y ++ " " ++ np-form accusative z
  predicate t a (to-dative v z y) simple-dative =
    transfer-form t a v ++ " " ++ np-form accusative z ++ " to " ++ np-form accusative y
  predicate t a (object-predicate v y c) simple-object-predicate =
    predicator-form t a v ++ " " ++ np-form accusative y ++ " " ++ adjective-form c

subject-form : NP referential → String
subject-form x = capitalize (np-form nominative x)

linearize : (s : Sentence) → DeclarativeForm s → String
linearize (simple x v) (affirmative t {{shape}}) =
  subject-form x ++ " " ++ predicate t (agreement x) v shape ++ "."
