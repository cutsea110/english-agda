{-# OPTIONS --safe #-}
module English.Nominal where

open import English.Features public

data Fixed : Set where
  johnName maryName benName patName colorRed : Fixed

data Noun : Countability → Set where
  bookN problemN appleN computerN chairN hospitalN dentistN personN : Noun count
  riverN deerN throneN castleN manN telescopeN studentN thingN : Noun count
  teacherN penN goalN : Noun count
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

-- Lexical antecedent classes for restrictive relatives. This choice
-- depends on the head noun, independently of a context's referents.
data HeadClass : Set where
  personal nonpersonal : HeadClass

head-class : ∀ {c} → Noun c → HeadClass
head-class personN = personal
head-class manN = personal
head-class dentistN = personal
head-class studentN = personal
head-class teacherN = personal
head-class _ = nonpersonal

data Relativizer : HeadClass → Set where
  thatR : ∀ {h} → Relativizer h
  whoR : Relativizer personal
  whichR : Relativizer nonpersonal

-- Syntax supplies the types of relatives, infinitival subjects and
-- infinitival modifiers. A subject clause is not a referential object.
data NounPhrase (R : HeadClass → Set) (I M : Set) : SubjectKind → Set where
  fixed : Fixed → NounPhrase R I M referential
  common : ∀ {c n} → Determiner c n → Modifier → Noun c → NounPhrase R I M referential
  with-noun : ∀ {c n} → Determiner c n → Modifier → Noun c →
              NounPhrase R I M referential → NounPhrase R I M referential
  relativized : ∀ {c n} → Determiner c n → Modifier → (x : Noun c) → Inflection →
                R (head-class x) → NounPhrase R I M referential
  to-modified : ∀ {c n} → Determiner c n → Modifier → Noun c → M → NounPhrase R I M referential
  to-subject : I → NounPhrase R I M infinitival
  pro : Pronoun → NounPhrase R I M referential
  it : NounPhrase R I M weather
  there : NounPhrase R I M existential

-- Canonical mentions used by the original examples.
ref : ∀ {R I M} → Entity → NounPhrase R I M referential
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
ref goalE = common theD plain goalN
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
