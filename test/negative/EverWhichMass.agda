{-# OPTIONS --safe #-}
module EverWhichMass where
open import English.DSL
open import English.Clause

bad : EverClause
bad = nominal-ever (which singular plain newsN) (simple-positive present) (subject-site (unary happenV))
