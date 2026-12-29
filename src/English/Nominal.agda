{-# OPTIONS --safe #-}
module English.Nominal where

open import English.Features public

data Fixed : Set where
  johnName maryName benName patName colorRed : Fixed

data Noun : Countability → Set where
  bookN problemN appleN computerN chairN hospitalN dentistN personN : Noun count
  riverN deerN throneN castleN : Noun count
  waterN : Noun mass

data Determiner : Countability → Number → Set where
  thisD theD : ∀ {c} → Determiner c singular
  aD : Determiner count singular
  theseD thePluralD barePlural : Determiner count plural
  bareMass : Determiner mass singular

data Adjective : Set where
  redA oldA carefulA happyA : Adjective

data Modifier : Set where
  plain : Modifier
  modified : Adjective → Modifier

data NP : SubjectKind → Set where
  fixed : Fixed → NP referential
  common : ∀ {c n} → Determiner c n → Modifier → Noun c → NP referential
  pro : Pronoun → NP referential
  it : NP weather
  there : NP existential

-- Canonical mentions used by the original examples.
ref : Entity → NP referential
ref johnE = fixed johnName
ref maryE = fixed maryName
ref benE = fixed benName
ref patE = fixed patName
ref redE = fixed colorRed
ref bookE = common thisD plain bookN
ref problemE = common thisD plain problemN
ref personE = common aD plain personN
ref appleE = common theD plain appleN
ref computerE = common theD plain computerN
ref chairE = common theD plain chairN
ref hospitalE = common theD plain hospitalN
ref dentistE = common theD plain dentistN
ref riverE = common theD plain riverN
ref deerE = common theD plain deerN
ref throneE = common theD plain throneN
ref castleE = common theD plain castleN
ref waterE = common bareMass plain waterN
