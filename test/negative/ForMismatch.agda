{-# OPTIONS --safe #-}
module ForMismatch where
open import English.DSL

bad : ToClause
bad = to-clause (for-subject it) simple-aspect sleep
