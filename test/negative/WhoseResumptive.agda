{-# OPTIONS --safe #-}
module WhoseResumptive where
open import English.DSL

bad : WhBody
bad = wh-site (whose singular plain bookN) (object-site direct mary (read-book (pro itP)))
