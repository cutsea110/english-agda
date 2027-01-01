{-# OPTIONS --safe #-}
module ArrivalObject where
open import English.DSL

bad : Sentence
bad = john does transitive (lexical-svo (licensed-use arriveL refl)) mary
