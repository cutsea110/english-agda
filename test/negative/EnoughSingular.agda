{-# OPTIONS --safe #-}
module EnoughSingular where
open import English.DSL

bad : Determiner count singular
bad = enoughPlural
