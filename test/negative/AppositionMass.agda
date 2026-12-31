{-# OPTIONS --safe #-}
module AppositionMass where
open import English.DSL
open import English.Clause

bad : NP referential
bad = apposed johnName refl (by-class plain newsN)
