{-# OPTIONS --safe #-}
module English.Semantics where

open import English.Syntax public
open _×_

-- A symbolic meaning, not a truth evaluator. Voice is normalized for the
-- explicit-agent example fragment. The generic person is a simplifying
-- placeholder, NOT a complete account of existential/passive semantics.
data Proposition : Set where
  one : Unary → Entity → Proposition
  two : Binary → Entity → Entity → Proposition
  pp : PrepVerb → Entity → Entity → Proposition
  admission : Entity → Entity → Proposition
  raining existing-problem : Proposition
  classroom : Proposition → Proposition
  sr : SubjectRaiser → Proposition → Proposition
  sc : SubjectController → Entity → Proposition → Proposition
  orise : ObjectRaiser → Entity → Proposition → Proposition
  oc : ObjectController → Entity → Entity → Proposition → Proposition
  difficulty : ToughAdjective → Proposition → Proposition
  excessive : Gradable → Entity → Proposition → Proposition

vp-meaning : ∀ {k} → NP k → VP k closed → Proposition
vp-meaning (ref x) (unary v) = one v x
vp-meaning it rain = raining
vp-meaning there be-a-problem = existing-problem
vp-meaning (ref x) (transitive v (ref y)) = two v x y
vp-meaning (ref x) (passive v) = two v personE x
vp-meaning (ref x) (passive-by v (ref y)) = two v y x
vp-meaning (ref x) (with-prep v (ref y)) = pp v x y
vp-meaning (ref x) (admitted-to (ref y)) = admission x y
vp-meaning x (raise-s r v) = sr r (vp-meaning x v)
vp-meaning x (control-s c v) = sc c (entity x) (vp-meaning x v)
vp-meaning x (raise-o r y v) = orise r (entity x) (vp-meaning y v)
vp-meaning x (control-o c y v) = oc c (entity x) (entity y) (vp-meaning y v)
vp-meaning x (in-class v) = classroom (vp-meaning x v)

generic-reading : ∀ {g} → NonSubject g → NP referential →
                  VP referential g → Proposition
generic-reading e x v = vp-meaning (ref personE) (fill-gap e x v)

degree-reading : ∀ {g} → NP referential → VP referential g → Proposition
degree-reading {closed} x v = vp-meaning x v
degree-reading {direct-object} x v = generic-reading direct x v
degree-reading {prep-object} x v = generic-reading prep x v

meaning : Sentence → Proposition
meaning (simple x v) = vp-meaning x v
meaning (tough a e x v) = difficulty a (generic-reading e x v)
meaning (degree a x v) = excessive a (entity x) (degree-reading x v)

-- A second judgment, deliberately NOT a condition on Sentence construction.
-- It represents the default literal reading in this finite ontology.
Appropriate : Proposition → Set
Appropriate (one v x) = Meets x (unaryFrame v)
Appropriate (two v x y) = Meets x (fst (binaryFrame v)) × Meets y (snd (binaryFrame v))
Appropriate (pp v x y) = Meets x (fst (prepFrame v)) × Meets y (snd (prepFrame v))
Appropriate (admission x y) = Meets x (arg patient animate) × Meets y (arg goal physical)
Appropriate raining = ⊤
Appropriate (classroom p) = Appropriate p
Appropriate existing-problem = ⊤
Appropriate (sr r p) = Appropriate p
Appropriate (sc c x p) = Meets x (subjectControlFrame c) × Appropriate p
Appropriate (orise r x p) = Meets x (objectRaisingFrame r) × Appropriate p
Appropriate (oc c x y p) =
  Meets x (fst (objectControlFrame c)) × Meets y (snd (objectControlFrame c)) × Appropriate p
Appropriate (difficulty a p) = Appropriate p
Appropriate (excessive a x p) = Appropriate p

Literal : Sentence → Set
Literal s = Appropriate (meaning s)
