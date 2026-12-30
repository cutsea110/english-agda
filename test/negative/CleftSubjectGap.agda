{-# OPTIONS --safe #-}
module CleftSubjectGap where
open import English.DSL
open import English.Clause

bad : Sentence
bad = cleft john (infl past positive no-modal simple-aspect) (subject-site read-gap)
