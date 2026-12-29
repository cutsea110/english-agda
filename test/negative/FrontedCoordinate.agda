{-# OPTIONS --safe #-}
module FrontedCoordinate where
open import English.DSL
open import English.Clause
i : Inflection
i = infl present positive no-modal simple-aspect
bad : ClauseForm (linked john sleep (coordinate andC) mary i leave)
bad = fronted {c = ifC} i
