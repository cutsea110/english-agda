{-# OPTIONS --safe #-}
module UnfilledAdjunct where
open import English.DSL
bad : Sentence
bad = linked mary leave (subordinate becauseC) john
  (infl past positive no-modal simple-aspect) read-gap
