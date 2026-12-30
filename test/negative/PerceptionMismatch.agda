{-# OPTIONS --safe #-}
module PerceptionMismatch where
open import English.DSL

bad : VP referential closed
bad = event-object seeEvent john whole rain
