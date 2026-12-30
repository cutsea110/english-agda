{-# OPTIONS --safe #-}
module EnoughFilled where
open import English.DSL

bad : VP referential closed
bad = enough-with easyAdj (head-object direct (for-subject mary) simple-aspect (read-book this-book))
