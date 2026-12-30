{-# OPTIONS --safe #-}
module PastMust where
open import English.Clause

bad : Inflection
bad = infl past positive (with-modal mustM) simple-aspect
