{-# OPTIONS --safe #-}
module UnassessedNaming where
open import English.DSL

bad : Sentence
bad = john does object-nominal (lexical-svoc (licensed-use readL refl)) mary ben
