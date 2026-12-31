{-# OPTIONS --safe #-}
module TellQuestion where
open import English.DSL
open import English.Clause

bad : Sentence
bad = direct-speech mary (report-tell john) (quote-polar john (simple-positive past) leave) refl
