{-# OPTIONS --safe #-}
module ImperativeWeather where
open import English.DSL
open import English.Clause

bad : Sentence
bad = imperative (command please positive singular rain)
