{-# OPTIONS --safe #-}
module English.DSL where

open import English.Semantics public
open import English.Clause using (Clause; clause)

john mary ben dentist pat this-problem this-book computer hospital chair river
  the-color-red apple deer throne castle : NP referential
john = ref johnE
mary = ref maryE
ben = ref benE
dentist = ref dentistE
pat = ref patE
this-problem = ref problemE
this-book = ref bookE
computer = ref computerE
hospital = ref hospitalE
chair = ref chairE
river = ref riverE
the-color-red = ref redE
apple = ref appleE
deer = ref deerE
throne = ref throneE
castle = ref castleE

these-books the-problem : NP referential
these-books = common theseD plain bookN
the-problem = common theD plain problemN

leave arrive come sleep be-careful be-his-favorite-color : VP referential closed
leave = unary leaveV
arrive = unary arriveV
come = unary comeV
sleep = unary sleepV
be-careful = copular carefulA
be-his-favorite-color = unary favoriteColorV

mention examine read-book fix thank eat : NP referential → VP referential closed
mention = transitive mentionV
examine = transitive examineV
read-book = transitive readV
fix = transitive fixV
thank = transitive thankV
eat = transitive eatV

mention-gap read-gap : VP referential direct-object
mention-gap = object-gap mentionV
read-gap = object-gap readV

talk-to-gap sit-on-gap swim-in-gap : VP referential prep-object
talk-to-gap = prep-gap talkToV
sit-on-gap = prep-gap sitOnV
swim-in-gap = prep-gap swimInV

be-mentioned : VP referential closed
be-mentioned = passive mentionV

be-examined-by : NP referential → VP referential closed
be-examined-by = passive-by examineV

be-admitted-to-gap : VP referential prep-object
be-admitted-to-gap = admitted-to-gap

infix 2 _does_ _tries-to_ _seems-to_ _is-likely-to_ _is-eager-to_
infix 2 _expects_to_ _believes_to_ _persuades_to_ _tells_to_
infix 2 _is-difficult-to_ _is-easy-to_ _is-hard-to_ _is-too-difficult-to_
infix 10 _in-this-class

_in-this-class : ∀ {k g} → VP k g → VP k g
_in-this-class = in-class

persuade_to_ : ∀ {g} → NP referential → VP referential g → VP referential g
persuade_to_ = control-o persuadeV

try-to : ∀ {g} → VP referential g → VP referential g
try-to = control-s tryV

-- Reuse an inflected clause without its root mood or punctuation.
embed-that : ∀ {s} → ComplementPredicate finite-that → Clause s → VP referential closed
embed-that {simple y v} c (clause i) = that-clause c y i v

embed-polar : ∀ {s} → ComplementPredicate finite-question → PolarMarker →
              Clause s → VP referential closed
embed-polar {simple y v} c m (clause i) = polar-clause c m y i v

_does_ : ∀ {k} → NP k → VP k closed → Sentence
_does_ = simple

_tries-to_ : NP referential → VP referential closed → Sentence
_tries-to_ x v = simple x (control-s tryV v)

_seems-to_ : ∀ {k} → NP k → VP k closed → Sentence
_seems-to_ x v = simple x (raise-s seemV v)

_is-likely-to_ : ∀ {k} → NP k → VP k closed → Sentence
_is-likely-to_ x v = simple x (raise-s likelyA v)

_is-eager-to_ : NP referential → VP referential closed → Sentence
_is-eager-to_ x v = simple x (control-s eagerA v)

_expects_to_ : ∀ {k} → NP referential → NP k → VP k closed → Sentence
_expects_to_ x y v = simple x (raise-o expectV y v)

_believes_to_ : ∀ {k} → NP referential → NP k → VP k closed → Sentence
_believes_to_ x y v = simple x (raise-o believeV y v)

_persuades_to_ : NP referential → NP referential → VP referential closed → Sentence
_persuades_to_ x y v = simple x (control-o persuadeV y v)

_tells_to_ : NP referential → NP referential → VP referential closed → Sentence
_tells_to_ x y v = simple x (control-o tellV y v)

_is-difficult-to_ : ∀ {g} → {{evidence : NonSubject g}} →
                    NP referential → VP referential g → Sentence
_is-difficult-to_ {{evidence}} = tough difficultA evidence

_is-easy-to_ : ∀ {g} → {{evidence : NonSubject g}} →
                NP referential → VP referential g → Sentence
_is-easy-to_ {{evidence}} = tough easyA evidence

_is-hard-to_ : ∀ {g} → {{evidence : NonSubject g}} →
                NP referential → VP referential g → Sentence
_is-hard-to_ {{evidence}} = tough hardA evidence

_is-too-difficult-to_ : ∀ {g} → NP referential → VP referential g → Sentence
_is-too-difficult-to_ = degree difficultG
