{-# OPTIONS --safe #-}
module MarkedPurposeGap where
open import English.DSL

-- Compare purpose-question with short to in Positive.
bad : Dependency
bad = object-site direct john
  (purpose-vp (sv-head coming) (extended-purpose inOrder positive) simple-aspect (object-gap seeV))
