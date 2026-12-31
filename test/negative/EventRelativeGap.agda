{-# OPTIONS --safe #-}
module EventRelativeGap where
open import English.DSL
open import English.Clause

bad : Sentence
bad = clause-relative john leave (simple-positive past) (object-gap surpriseV)
