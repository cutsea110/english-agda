{-# OPTIONS --safe #-}
module AdverbQuestionGap where
open import English.DSL

bad : AdverbBody
bad = adverb-site whereQ john read-gap refl
