{-# OPTIONS --safe #-}
module NominalInfinitiveGap where
open import English.DSL

bad : ToClause
bad = to-clause implicit-subject simple-aspect read-gap
