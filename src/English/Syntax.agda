{-# OPTIONS --safe #-}
module English.Syntax where

open import English.Lexicon public

-- A VP has an unsatisfied subject of kind k and at most one residual
-- non-subject complement. The indices are a small HPSG-inspired VAL model.
data VP : SubjectKind → Gap → Set where
  unary       : Unary → VP referential closed
  copular     : Adjective → VP referential closed
  rain        : VP weather closed
  be-a-problem : VP existential closed
  transitive  : Binary → NP referential → VP referential closed
  double-object : Transfer alternating → NP referential → NP referential → VP referential closed
  to-dative : ∀ {f} → Transfer f → NP referential → NP referential → VP referential closed
  object-predicate : ObjectPredicator → NP referential → Adjective → VP referential closed
  object-gap  : Binary → VP referential direct-object
  passive     : Binary → VP referential closed
  passive-by  : Binary → NP referential → VP referential closed
  with-prep   : PrepVerb → NP referential → VP referential closed
  prep-gap    : PrepVerb → VP referential prep-object
  -- A passive may still have an outstanding prepositional complement.
  admitted-to : NP referential → VP referential closed
  admitted-to-gap : VP referential prep-object

  -- Embedding preserves outstanding dependencies. A raiser shares the
  -- subject requirement k. A controller supplies a referential argument.
  raise-s : ∀ {k g} → SubjectRaiser → VP k g → VP k g
  control-s : ∀ {g} → SubjectController → VP referential g → VP referential g
  raise-o : ∀ {k g} → ObjectRaiser → NP k → VP k g → VP referential g
  control-o : ∀ {g} → ObjectController → NP referential →
              VP referential g → VP referential g
  in-class : ∀ {k g} → VP k g → VP k g

-- Saturation for interpretation only. No syntactic movement is simulated.
fill-gap : ∀ {k g} → NonSubject g → NP referential → VP k g → VP k closed
fill-gap direct x (object-gap v) = transitive v x
fill-gap prep x (prep-gap v) = with-prep v x
fill-gap prep x admitted-to-gap = admitted-to x
fill-gap e x (raise-s r v) = raise-s r (fill-gap e x v)
fill-gap e x (control-s c v) = control-s c (fill-gap e x v)
fill-gap e x (raise-o r y v) = raise-o r y (fill-gap e x v)
fill-gap e x (control-o c y v) = control-o c y (fill-gap e x v)
fill-gap e x (in-class v) = in-class (fill-gap e x v)

data Sentence : Set where
  simple : ∀ {k} → NP k → VP k closed → Sentence
  tough : ∀ {g} → ToughAdjective → NonSubject g → NP referential →
          VP referential g → Sentence
  degree : ∀ {g} → Gradable → NP referential → VP referential g → Sentence
