{-# OPTIONS --safe #-}
module FrontedWeather where
open import English.DSL

bad : WhBody
bad = pp-site talkToV simple-path (simple-wh who) it
