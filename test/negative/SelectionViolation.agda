{-# OPTIONS --safe #-}
module SelectionViolation where
open import English.DSL
-- Sentence type-checks, but the literal-appropriateness proof fails.
bad : ∀ ρ → Literal ρ (the-color-red tries-to be-his-favorite-color)
bad ρ = refl , refl
