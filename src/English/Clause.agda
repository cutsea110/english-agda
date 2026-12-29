{-# OPTIONS --safe #-}
module English.Clause where

open import English.Syntax

data Mood : Set where
  declarative interrogative : Mood

data Polarity : Set where
  positive negative : Polarity

data Modal : Set where
  canM willM mayM : Modal

data Modality : Set where
  no-modal : Modality
  with-modal : Modal → Modality

data Aspect : Set where
  simple-aspect progressive perfect perfect-progressive : Aspect

record Inflection : Set where
  constructor infl
  field
    tense : Tense
    polarity : Polarity
    modality : Modality
    aspect : Aspect

-- A clause keeps its subject and predicate together across inversion.
data SimpleVP : VP referential closed → Set where
  instance
    simple-unary : ∀ {v} → SimpleVP (unary v)
    simple-copular : ∀ {a} → SimpleVP (copular a)
    simple-transitive : ∀ {v y} → SimpleVP (transitive v y)
    simple-double : ∀ {v y z} → SimpleVP (double-object v y z)
    simple-dative : ∀ {f} {v : Transfer f} {z y} → SimpleVP (to-dative v z y)
    simple-object-predicate : ∀ {v y a} → SimpleVP (object-predicate v y a)
    simple-passive : ∀ {v} → SimpleVP (passive v)
    simple-passive-by : ∀ {v y} → SimpleVP (passive-by v y)

data Clause : Sentence → Set where
  clause : ∀ {x v} → Inflection → {{_ : SimpleVP v}} → Clause (simple x v)

data ClauseForm (s : Sentence) : Set where
  utter : Mood → Clause s → ClauseForm s

pattern statement c = utter declarative c
pattern question c = utter interrogative c
pattern affirmative t = statement (clause (infl t positive no-modal simple-aspect))
pattern present-affirmative = affirmative present
pattern past-affirmative = affirmative past

-- Each auxiliary selects the form of the next verb, even if it is another auxiliary.
data VerbForm : Set where
  finite bare ing participle : VerbForm

data Auxiliary : VerbForm → VerbForm → Set where
  support : Auxiliary finite bare
  modal : Modal → Auxiliary finite bare
  perfect-have : ∀ {f} → Auxiliary f participle
  progressive-be : ∀ {f} → Auxiliary f ing
  passive-be : ∀ {f} → Auxiliary f participle

data Chain : VerbForm → Set where
  main : (f : VerbForm) → Chain f
  linking-be : (f : VerbForm) → Chain f
  _▹_ : ∀ {f g} → Auxiliary f g → Chain g → Chain f

infixr 5 _▹_

data Head : Set where
  lexical linking passive-head : Head

private
  core : Head → (f : VerbForm) → Chain f
  core lexical f = main f
  core linking f = linking-be f
  core passive-head f = passive-be ▹ main participle

  aspect-chain : Head → Aspect → (f : VerbForm) → Chain f
  aspect-chain h simple-aspect f = core h f
  aspect-chain h progressive f = progressive-be ▹ core h ing
  aspect-chain h perfect f = perfect-have ▹ core h participle
  aspect-chain h perfect-progressive f = perfect-have ▹ progressive-be ▹ core h ing

-- The only finite lexical verb without an auxiliary is in a positive statement.
chain : Mood → Inflection → Head → Chain finite
chain declarative (infl _ positive no-modal simple-aspect) lexical = main finite
chain _ (infl _ _ no-modal simple-aspect) lexical = support ▹ main bare
chain _ (infl _ _ no-modal a) h = aspect-chain h a finite
chain _ (infl _ _ (with-modal m) a) h = modal m ▹ aspect-chain h a bare
