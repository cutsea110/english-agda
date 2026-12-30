{-# OPTIONS --safe #-}
module ContactClosed where
open import English.DSL

bad : NP referential
bad = relativized theD plain studentN (infl present positive no-modal simple-aspect)
        (contact direct mary sleep)
