{-# OPTIONS --safe #-}
module AbsoluteYounger where
open import English.DSL

bad : VP referential closed
bad = extent (measure tenNum yearU) (age-scale younger-age) refl
