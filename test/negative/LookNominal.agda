{-# OPTIONS --safe #-}
module LookNominal where
open import English.DSL

bad : VP referential closed
bad = link-nominal lookV refl (common aD plain teacherN)
