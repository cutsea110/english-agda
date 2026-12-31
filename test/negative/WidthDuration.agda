{-# OPTIONS --safe #-}
module WidthDuration where
open import English.DSL

bad : VP referential closed
bad = extent (measure tenNum hourU) width-scale refl
