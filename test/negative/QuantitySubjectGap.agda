{-# OPTIONS --safe #-}
module QuantitySubjectGap where
open import English.DSL

bad : WhBody
bad = wh-site (how-many plain boyN) (subject-site read-gap)
