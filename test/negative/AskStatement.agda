{-# OPTIONS --safe #-}
module AskStatement where
open import English.DSL
open import English.Clause

bad : Sentence
bad = direct-speech mary (report-ask nothing) (quote-statement john (simple-positive past) leave) refl
