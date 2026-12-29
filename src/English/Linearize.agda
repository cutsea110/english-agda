{-# OPTIONS --safe #-}
module English.Linearize where

open import Agda.Builtin.Char using (primToUpper)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringToList; primStringFromList)
  renaming (primStringAppend to infixr 5 _++_)
open import English.Clause public
open import English.Morphology
open import English.Syntax

capitalize : String → String
capitalize word with primStringToList word
... | [] = word
... | c ∷ cs = primStringFromList (primToUpper c ∷ cs)

-- The parser uses the same split around the subject as the generator.
record Layout : Set where
  constructor layout
  field
    before after : List String
    selected : VerbForm

private
  record Group : Set where
    constructor group
    field
      auxiliaries : List String
      selected : VerbForm

  spell : ∀ {f} → Tense → Agreement → Chain f → Group
  spell t a (main f) = group [] f
  spell t a (linking-be f) = group (be-form t a f ∷ []) f
  spell t a (aux ▹ rest) with spell t a rest
  ... | group words f = group (aux-form t a aux ∷ words) f

  negate : Polarity → List String → List String
  negate positive xs = xs
  negate negative xs = "not" ∷ xs

  position : Mood → Polarity → Group → Layout
  position _ _ (group [] f) = layout [] [] f
  position declarative negative (group ("can" ∷ vs) f) = layout [] ("cannot" ∷ vs) f
  position declarative p (group (v ∷ vs) f) = layout [] (v ∷ negate p vs) f
  position interrogative p (group (v ∷ vs) f) = layout (capitalize v ∷ []) (negate p vs) f

verb-layout : Mood → Inflection → Head → Agreement → Layout
verb-layout m i h a = position m (Inflection.polarity i)
  (spell (Inflection.tense i) a (chain m i h))

subject-form : Mood → NP referential → String
subject-form declarative x = capitalize (np-form nominative x)
subject-form interrogative x = np-form nominative x

punctuation : Mood → String
punctuation declarative = "."
punctuation interrogative = "?"

private
  prefix : List String → String → String
  prefix [] s = s
  prefix (w ∷ ws) s = w ++ " " ++ prefix ws s

  head : (v : VP referential closed) → SimpleVP v → Head
  head (unary favoriteColorV) simple-unary = linking
  head (copular _) simple-copular = linking
  head (passive _) simple-passive = passive-head
  head (passive-by _ _) simple-passive-by = passive-head
  head _ _ = lexical

  predicate : Tense → Agreement → VerbForm → (v : VP referential closed) → SimpleVP v → String
  predicate t a f (unary v) simple-unary = unary-form t a f v
  predicate t a f (copular c) simple-copular = adjective-form c
  predicate t a f (transitive v y) simple-transitive =
    binary-form t a f v ++ " " ++ np-form accusative y
  predicate t a f (double-object v y z) simple-double =
    transfer-form t a f v ++ " " ++ np-form accusative y ++ " " ++ np-form accusative z
  predicate t a f (to-dative v z y) simple-dative =
    transfer-form t a f v ++ " " ++ np-form accusative z ++ " to " ++ np-form accusative y
  predicate t a f (object-predicate v y c) simple-object-predicate =
    predicator-form t a f v ++ " " ++ np-form accusative y ++ " " ++ adjective-form c
  predicate t a f (passive v) simple-passive = binary-form t a f v
  predicate t a f (passive-by v y) simple-passive-by =
    binary-form t a f v ++ " by " ++ np-form accusative y

linearize : (s : Sentence) → ClauseForm s → String
linearize (simple x v) (utter m (clause i {{shape}}))
  with verb-layout m i (head v shape) (agreement x)
... | layout before after f =
  prefix before (subject-form m x ++ " " ++
    prefix after (predicate (Inflection.tense i) (agreement x) f v shape)) ++ punctuation m
