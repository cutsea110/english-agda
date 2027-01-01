{-# OPTIONS --safe #-}
module PurposeThatGap where
open import English.DSL

bad : Sentence
bad = linked john leave (subordinate soThatC) mary
  (infl past positive (with-modal canM) simple-aspect) read-gap
