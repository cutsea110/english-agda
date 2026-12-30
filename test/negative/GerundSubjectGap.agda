{-# OPTIONS --safe #-}
module GerundSubjectGap where
open import English.DSL

bad : Sentence
bad = ing-subject (bare-ing simple-ing read-gap) does (clause-property funA)
