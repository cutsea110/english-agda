{-# OPTIONS --safe #-}
module AppositionName where
open import English.DSL
open import English.Clause

bad : NP referential
bad = apposed colorRed refl (by-relation identifying iRef friendN)
