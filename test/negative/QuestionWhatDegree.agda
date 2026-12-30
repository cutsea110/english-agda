{-# OPTIONS --safe #-}
module QuestionWhatDegree where
open import English.DSL

bad : Sentence
bad = how-question (whatArt oneCount plain bookN) refl (nominal-predicate refl mary present)
