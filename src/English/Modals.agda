{-# OPTIONS --safe #-}
module English.Modals where

open import Agda.Builtin.List using (List; []; _∷_)
open import English.Clause
open import English.Syntax

-- Keep the tree unique when one form admits several interpretations.
-- These are possible uses, not a claim about the speaker's intention.
data ModalUse : Set where
  ability permission possibility request prediction intention offer
    obligation inference advice expectation retrospective necessity courage : ModalUse
  conditional-result conditional-possibility habitual : ModalUse

data ModalTime : Set where
  open-time past-time prior-completion : ModalTime

data ModalNegation : Set where
  unnegated negates-event negates-modal : ModalNegation

record ModalReading : Set where
  constructor modal-reading
  field
    use : ModalUse
    event-time : ModalTime
    negation : ModalNegation

-- One layer is enough to compare "need not" with "does not have to".
-- Preserve the selected VP, including its subject requirement and gap.
-- Outer perfect/progressive on a lexical verb is not a perfect/progressive
-- on its complement, so do not collapse those two layers.
data ModalView (k : SubjectKind) (g : Gap) : Set where
  plain-vp : ModalView k g
  operator : Modal → Aspect → VP k g → ModalView k g

modal-view : ∀ {k g} → Inflection → VP k g → ModalView k g
modal-view (infl _ _ (with-modal m) a) v = operator m a v
modal-view (infl _ _ no-modal simple-aspect) (raise-s-with haveToV a v) = operator needM a v
modal-view (infl _ _ no-modal simple-aspect) (raise-s-with needToV a v) = operator needM a v
modal-view (infl _ _ no-modal simple-aspect) (control-s-with ableA a v) = operator canM a v
modal-view (infl _ _ no-modal simple-aspect) (control-s-with dareV a v) = operator dareM a v
modal-view (infl _ _ no-modal simple-aspect) (bare-dare a v) = operator dareM a v
modal-view _ _ = plain-vp

-- The permission reading of may not overrides the default order.
negation-of : Polarity → Modal → ModalNegation
negation-of positive _ = unnegated
negation-of negative canM = negates-modal
negation-of negative needM = negates-modal
negation-of negative dareM = negates-modal
negation-of negative _ = negates-event

private
  timing : Tense → Aspect → ModalTime
  timing _ perfect = prior-completion
  timing _ perfect-progressive = prior-completion
  timing present _ = open-time
  timing past _ = past-time

  -- A past-shaped modal can mark remoteness instead of past time.
  uses : Mood → Tense → Modal → ModalTime → ModalNegation → List ModalReading
  uses mood t m time n = choices m
    where
    same : ModalUse → ModalReading
    same u = modal-reading u time n

    remote : ModalUse → ModalReading
    remote u = modal-reading u (nonpast time) n
      where
      nonpast : ModalTime → ModalTime
      nonpast past-time = open-time
      nonpast r = r

    requests : Mood → ModalTime → List ModalReading
    requests interrogative open-time = remote request ∷ []
    requests interrogative past-time = remote request ∷ []
    requests _ _ = []

    recommendation : ModalTime → List ModalReading
    recommendation prior-completion = same retrospective ∷ same expectation ∷ []
    recommendation _ = same advice ∷ same expectation ∷ []

    choices : Modal → List ModalReading
    choices mustM = must-uses time
      where
      must-uses : ModalTime → List ModalReading
      must-uses prior-completion = same inference ∷ same obligation ∷ []
      must-uses _ = same obligation ∷ same inference ∷ []
    choices shallM = shall-uses mood
      where
      shall-uses : Mood → List ModalReading
      shall-uses interrogative = same offer ∷ []
      shall-uses declarative = same intention ∷ same obligation ∷ []
    choices shouldM = recommendation time
    choices oughtM = recommendation time
    choices needM = same necessity ∷ []
    choices dareM = same courage ∷ []
    choices canM = can-uses t
      where
      can-uses : Tense → List ModalReading
      can-uses present = same ability ∷ same permission ∷ requests mood time
      can-uses past = same ability ∷ remote possibility ∷ requests mood time
    choices mayM = may-uses t n
      where
      may-uses : Tense → ModalNegation → List ModalReading
      may-uses past _ = remote possibility ∷ []
      may-uses present negates-event = same possibility ∷ modal-reading permission time negates-modal ∷ []
      may-uses present _ = same possibility ∷ same permission ∷ []
    choices willM = remote prediction ∷ remote intention ∷ requests mood time

modal-readings : ∀ {k g} → Mood → Inflection → VP k g → List ModalReading
modal-readings mood i@(infl t p form _) v with modal-view i v
... | plain-vp = []
... | operator m a _ with form
...   | with-modal _ = uses mood t m (timing t a) (negation-of p m)
...   | no-modal = modal-reading (lexical-use m) (timing t a) (negation-of p m) ∷ []
  where
  lexical-use : Modal → ModalUse
  lexical-use canM = ability
  lexical-use dareM = courage
  lexical-use _ = necessity
