{-# OPTIONS --safe #-}
module WhoBook where
open import English.DSL

bad : NP referential
bad = relativized theD plain bookN (infl past positive no-modal simple-aspect)
        (marked whoR (object-site direct mary read-gap))
