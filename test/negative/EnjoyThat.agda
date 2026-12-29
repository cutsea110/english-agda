{-# OPTIONS --safe #-}
module EnjoyThat where
open import English.DSL
bad : Sentence
bad = john does (that-clause enjoyV mary
  (infl present positive no-modal simple-aspect) (read-book this-book))
