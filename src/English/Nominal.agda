{-# OPTIONS --safe #-}
module English.Nominal where

open import English.Features public

data Fixed : Set where
  johnName maryName benName patName colorRed : Fixed

data Noun : Countability → Set where
  bookN problemN appleN computerN chairN hospitalN dentistN personN : Noun count
  riverN deerN throneN castleN manN telescopeN studentN thingN : Noun count
  teacherN penN : Noun count
  waterN : Noun mass

data Determiner : Countability → Number → Set where
  thisD thatD theD : ∀ {c} → Determiner c singular
  aD everyD : Determiner count singular
  theseD thoseD thePluralD barePlural : Determiner count plural
  bareMass : Determiner mass singular

data Adjective : Set where
  redA oldA carefulA happyA : Adjective

data Modifier : Set where
  plain : Modifier
  modified : Adjective → Modifier

-- R is the clause attached to a common nominal. Syntax supplies the
-- recursive type, so lexical entries need no knowledge of VP structure.
data NounPhrase (R : Set) : SubjectKind → Set where
  fixed : Fixed → NounPhrase R referential
  common : ∀ {c n} → Determiner c n → Modifier → Noun c → NounPhrase R referential
  with-noun : ∀ {c n} → Determiner c n → Modifier → Noun c →
              NounPhrase R referential → NounPhrase R referential
  relative : ∀ {c n} → Determiner c n → Modifier → Noun c → Inflection → R →
             NounPhrase R referential
  pro : Pronoun → NounPhrase R referential
  it : NounPhrase R weather
  there : NounPhrase R existential

-- Canonical mentions used by the original examples.
ref : ∀ {R} → Entity → NounPhrase R referential
ref johnE = fixed johnName
ref maryE = fixed maryName
ref benE = fixed benName
ref patE = fixed patName
ref redE = fixed colorRed
ref bookE = common thisD plain bookN
ref problemE = common thisD plain problemN
ref personE = common aD plain personN
ref thingE = common aD plain thingN
ref manE = common aD plain manN
ref telescopeE = common aD plain telescopeN
ref studentE = common aD plain studentN
ref teacherE = common aD plain teacherN
ref penE = common aD plain penN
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
