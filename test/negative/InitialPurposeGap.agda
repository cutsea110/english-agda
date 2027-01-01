{-# OPTIONS --safe #-}
module InitialPurposeGap where
open import English.DSL
open import English.Linearize

bad : ClauseForm (john does purpose coming simple-aspect (examine mary))
bad = initial-purpose {v = read-gap} (infl past positive no-modal simple-aspect)
