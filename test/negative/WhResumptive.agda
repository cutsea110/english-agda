{-# OPTIONS --safe #-}
module WhResumptive where
open import English.DSL
bad : Sentence
bad = wh (which singular plain bookN) (object-site direct mary (read-book (pro itP)))
