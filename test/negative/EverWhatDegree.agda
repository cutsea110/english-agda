{-# OPTIONS --safe #-}
module EverWhatDegree where
open import English.DSL
open import English.Clause

bad : EverClause
bad = degree-ever (whatArt oneCount plain problemN) refl (nominal-predicate refl mary present)
