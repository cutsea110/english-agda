{-# OPTIONS --safe #-}
module NegativeGerundGap where
open import English.DSL

bad : Gerund
bad = implicit-ing (ing-infl negative simple-ing) read-gap
