{-# OPTIONS --safe #-}
module AbsolutePartMismatch where
open import English.DSL

bad : ParticipialClause referential
bad = absolute-part john positive (ing-part simple-ing rain)
