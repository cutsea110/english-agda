{-# OPTIONS --safe #-}
module ExtrapositionWeather where
open import English.DSL

bad : VP weather closed
bad = extrapose-s (delayed-to importantA implicit-subject simple-aspect sleep)
