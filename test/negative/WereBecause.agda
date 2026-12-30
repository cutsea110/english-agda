{-# OPTIONS --safe #-}
module WereBecause where
open import English.DSL
open import English.Linearize

bad : ClauseForm (linked john leave (subordinate becauseC) mary
  (infl past positive no-modal simple-aspect) (copular tiredA))
bad = were-if before-main (infl past positive (with-modal willM) simple-aspect) refl refl
