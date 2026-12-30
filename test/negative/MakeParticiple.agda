{-# OPTIONS --safe #-}
module MakeParticiple where
open import English.DSL

bad : VP referential closed
bad = event-object makeEvent mary (ongoing refl) leave
