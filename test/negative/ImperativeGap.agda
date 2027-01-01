{-# OPTIONS --safe #-}
module ImperativeGap where
open import English.DSL
open import English.Clause

bad : Sentence
bad = imperative (command plain-command negative singular read-gap)
