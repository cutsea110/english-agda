{-# OPTIONS --safe #-}
module FreeRelativeGap where
open import English.DSL
open import English.Clause

bad : NP referential
bad = free-relative who (simple-positive present) (subject-site (object-gap examineV))
