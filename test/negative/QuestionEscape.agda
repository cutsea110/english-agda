{-# OPTIONS --safe #-}
module QuestionEscape where
open import English.DSL
-- The embedded wh phrase has already bound the object of read.
bad : Dependency
bad = object-site direct john
  (wh-clause knowV what (infl past positive no-modal simple-aspect) (object-site direct mary read-gap))
