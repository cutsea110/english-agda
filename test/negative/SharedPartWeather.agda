{-# OPTIONS --safe #-}
module SharedPartWeather where
open import English.DSL

bad : ParticipialClause weather
bad = shared-part positive (ing-part simple-ing sleep)
