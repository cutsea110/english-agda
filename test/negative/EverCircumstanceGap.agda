{-# OPTIONS --safe #-}
module EverCircumstanceGap where
open import English.DSL
open import English.Clause

bad : EverClause
bad = adverbial-ever timeAdv mary (simple-positive present) (object-gap examineV)
