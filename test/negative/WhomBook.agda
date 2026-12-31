{-# OPTIONS --safe #-}
module WhomBook where
open import English.DSL
open import English.Clause

bad : NP referential
bad = relativized theD plain bookN (simple-positive past)
        (objective-whom direct mary (object-gap readV))
