{-# OPTIONS --safe #-}
module OneOfSingular where
open import English.DSL

bad : Rank singular singular
bad = one-of
