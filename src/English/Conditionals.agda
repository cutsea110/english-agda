{-# OPTIONS --safe #-}
module English.Conditionals where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Clause
open import English.Syntax
open import English.Modals
open import English.Parse using (Analysis; written)

-- The two arguments of imagined are always condition then consequence,
-- independently of the order of the clauses in the input.
data ReferenceTime : Set where
  nonpast earlier : ReferenceTime

data ConditionalReading : Set where
  open-present open-future open-past past-habit : ConditionalReading
  imagined : ReferenceTime → ReferenceTime → ConditionalReading
  other-condition : ConditionalReading

private
  reference : Aspect → ReferenceTime
  reference perfect = earlier
  reference perfect-progressive = earlier
  reference _ = nonpast

  -- Simple past + would can also describe what regularly happened.
  -- An overt irrealis were cannot supply this indicative alternative.
  historical : ReferenceTime → Inflection → List ConditionalReading
  historical nonpast (infl past _ (with-modal willM) simple-aspect) = past-habit ∷ []
  historical nonpast (infl past _ (with-modal canM) simple-aspect) = open-past ∷ []
  historical _ _ = []

  ordinary : Inflection → Inflection → List ConditionalReading
  ordinary (infl present _ no-modal _) (infl present _ no-modal _) = open-present ∷ []
  ordinary (infl present _ no-modal _) (infl present _ (with-modal willM) _) = open-future ∷ []
  ordinary (infl past _ no-modal _) (infl past _ no-modal _) = open-past ∷ []
  ordinary (infl past _ no-modal a) i with remote-result i
  ... | true = imagined (reference a) (reference (Inflection.aspect i)) ∷ historical (reference a) i
  ... | false = other-condition ∷ []
  -- E.g. volitional will in an if-clause is outside this classification.
  ordinary _ _ = other-condition ∷ []

condition-uses : (s : Sentence) → ClauseForm s → List ConditionalReading
condition-uses (linked _ _ (subordinate ifC) _ j _) (connect i) = ordinary j i
condition-uses (linked _ _ (subordinate ifC) _ j _) (fronted i) = ordinary j i
condition-uses (linked _ _ _ _ _ _) (were-if _ i _ _) =
  imagined nonpast (reference (Inflection.aspect i)) ∷ []
condition-uses _ _ = []

conditional-readings : Analysis → List ConditionalReading
conditional-readings (written s f _) = condition-uses s f

-- The conditional licenses a use of would distinct from prediction
-- and intention. Do not report both of those defaults on this reading.
consequent-readings : ∀ {k} → List ConditionalReading → Inflection → VP k closed → List ModalReading
consequent-readings (imagined _ time ∷ rest) (infl _ p (with-modal m) _) _ =
  modal-reading (force m) (timing time) (negation-of p m) ∷ alternative rest
  where
  force : Modal → ModalUse
  force canM = conditional-possibility
  force mayM = conditional-possibility
  force _ = conditional-result

  timing : ReferenceTime → ModalTime
  timing nonpast = open-time
  timing earlier = prior-completion

  alternative : List ConditionalReading → List ModalReading
  alternative (past-habit ∷ _) = modal-reading habitual past-time (negation-of p m) ∷ []
  alternative (open-past ∷ _) = modal-reading ability past-time (negation-of p m) ∷ []
  alternative _ = []
consequent-readings _ i v = modal-readings declarative i v
