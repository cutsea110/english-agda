{-# OPTIONS --safe #-}
module RelativeEscape where
open import English.DSL
-- The subject relative cannot leave a second dependency for the matrix.
bad : NP referential
bad = relative theD plain personN (infl past positive no-modal simple-aspect)
  (subject-site (object-gap examineV))
