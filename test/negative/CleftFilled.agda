{-# OPTIONS --safe #-}
module CleftFilled where
open import English.DSL
open import English.Clause

bad : Sentence
bad = cleft this-book (infl past positive no-modal simple-aspect)
  (object-site direct mary (read-book this-book))
