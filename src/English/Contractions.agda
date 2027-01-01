{-# OPTIONS --safe #-}
module English.Contractions where

open import Agda.Builtin.Char using (Char; primToLower)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.String using (String; primStringEquality; primStringToList; primStringFromList)
  renaming (primStringAppend to infixr 5 _++_)
open import English.Syntax
open import English.Linearize

-- A finite auxiliary can attach to the preceding word, or absorb not.
-- Only the finite layout is eligible, so lexical have stays independent.
data Reduction : Set where
  attached negated : String → String → Reduction

reductions : List Reduction
reductions =
  attached "'m" "am" ∷ attached "'re" "are" ∷
  attached "'s" "is" ∷ attached "'s" "has" ∷
  attached "'ve" "have" ∷ attached "'ll" "will" ∷
  attached "'d" "had" ∷ attached "'d" "would" ∷
  negated "isn't" "is" ∷ negated "aren't" "are" ∷ negated "aren't" "am" ∷
  negated "wasn't" "was" ∷ negated "weren't" "were" ∷
  negated "don't" "do" ∷ negated "doesn't" "does" ∷ negated "didn't" "did" ∷
  negated "haven't" "have" ∷ negated "hasn't" "has" ∷ negated "hadn't" "had" ∷
  negated "can't" "can" ∷ negated "couldn't" "could" ∷
  negated "won't" "will" ∷ negated "wouldn't" "would" ∷ negated "mightn't" "might" ∷
  negated "mustn't" "must" ∷ negated "shan't" "shall" ∷ negated "shouldn't" "should" ∷
  negated "oughtn't" "ought" ∷ negated "needn't" "need" ∷ negated "daren't" "dare" ∷ []

short-form : Reduction → String
short-form (attached w _) = w
short-form (negated w _) = w

private
  -- Keep punctuation as tokens and extra spaces as empty words.
  split : List Char → List (List Char)
  split [] = []
  split ('"' ∷ cs) = ('"' ∷ []) ∷ split cs
  split ('“' ∷ cs) = ('“' ∷ []) ∷ split cs
  split ('”' ∷ cs) = ('”' ∷ []) ∷ split cs
  split (' ' ∷ cs) = [] ∷ split cs
  split (',' ∷ ' ' ∷ cs) = [] ∷ (',' ∷ []) ∷ split cs
  split ('.' ∷ cs) = [] ∷ ('.' ∷ []) ∷ split cs
  split ('?' ∷ cs) = [] ∷ ('?' ∷ []) ∷ split cs
  split ('!' ∷ cs) = [] ∷ ('!' ∷ []) ∷ split cs
  -- Even an omitted end mark must not turn the last known word
  -- into an unknown one by absorbing its closing quote.
  split (c ∷ '"' ∷ cs) = (c ∷ []) ∷ ('"' ∷ []) ∷ split cs
  split (c ∷ '”' ∷ cs) = (c ∷ []) ∷ ('”' ∷ []) ∷ split cs
  split (c ∷ cs) with split cs
  ... | [] = (c ∷ []) ∷ []
  ... | w ∷ ws = (c ∷ w) ∷ ws

  strings : List (List Char) → List String
  strings [] = []
  strings (w ∷ ws) = primStringFromList w ∷ strings ws

words-of : String → List String
words-of s = strings (split (primStringToList s))

-- The suffix is a separate grammar token until the finite verb or
-- possessive determiner matches it. An input space cannot create one.
private
  straight : List Char → List Char
  straight [] = []
  straight ('’' ∷ cs) = '\'' ∷ straight cs
  straight (c ∷ cs) = c ∷ straight cs

  is-bound : String → List Reduction → Bool
  is-bound s [] = false
  is-bound s (negated _ _ ∷ rs) = is-bound s rs
  is-bound s (attached x _ ∷ rs) with primStringEquality s x
  ... | true = true
  ... | false = is-bound s rs

  reverse : List Char → List Char → List Char
  reverse [] acc = acc
  reverse (x ∷ xs) acc = reverse xs (x ∷ acc)

  separate : List Char → List Char → List String → List String
  separate [] rev rest = primStringFromList (reverse rev []) ∷ rest
  separate cs@('\'' ∷ _) rev rest with is-bound (primStringFromList cs) reductions
  ... | true = primStringFromList (reverse rev []) ∷ primStringFromList cs ∷ rest
  ... | false = primStringFromList (reverse rev cs) ∷ rest
  separate (c ∷ cs) rev rest = separate cs (c ∷ rev) rest

word-parts : String → List String → List String
word-parts w rest = separate (straight (primStringToList w)) [] rest

prepare : List String → List String
prepare [] = []
prepare (w ∷ ws) = word-parts w (prepare ws)

tokens : String → List String
tokens s = prepare (words-of s)

-- Match an observed contraction against the predicted order. In a
-- question, the negative marker belongs to the fronted auxiliary.
private
  reduce : Reduction → Layout → List Layout
  reduce (attached short long) (layout [] (v ∷ vs) f) with primStringEquality long v
  ... | true = layout [] (short ∷ vs) f ∷ []
  ... | false = []
  -- After a question phrase the inverted auxiliary can attach to
  -- the last word of that phrase ("Where's John?", "How's he been?").
  reduce (attached short long) (layout (v ∷ []) vs f) with primStringEquality long v
  ... | true = layout (short ∷ []) vs f ∷ []
  ... | false = []
  -- "Aren't I ...?" expands to "Am I not ...?". A statement with
  -- first-person singular agreement still requires "am not".
  reduce (negated _ "am") (layout [] _ _) = []
  reduce (negated short "can") (layout [] ("cannot" ∷ vs) f) = layout [] (short ∷ vs) f ∷ []
  reduce (negated short long) (layout [] (v ∷ "not" ∷ vs) f) with primStringEquality long v
  ... | true = layout [] (short ∷ vs) f ∷ []
  ... | false = []
  reduce (negated short long) (layout (v ∷ []) ("not" ∷ vs) f) with primStringEquality long v
  ... | true = layout (short ∷ []) vs f ∷ []
  ... | false with primStringEquality (capitalize long) v
  ...   | true = layout (capitalize short ∷ []) vs f ∷ []
  ...   | false = []
  reduce _ _ = []

  matching : String → List Reduction → List Reduction
  matching w [] = []
  matching w (r ∷ rs) with primStringEquality w (short-form r)
  ... | true = r ∷ matching w rs
  ... | false = matching w rs

  lowercase-initial : String → String
  lowercase-initial s with primStringToList s
  ... | [] = ""
  ... | c ∷ cs = primStringFromList (primToLower c ∷ cs)

at-verb : List String → List String → List Reduction
at-verb (v ∷ _) _ = matching (lowercase-initial v) reductions
at-verb [] (v ∷ _) = matching v reductions
at-verb [] [] = []

variants : List Reduction → Layout → List Layout
variants [] order = order ∷ []
variants (r ∷ rs) order with reduce r order
... | [] = variants rs order
... | alt ∷ _ = alt ∷ variants rs order

-- Only the differences from the generated clause are retained. A plain
-- sentence has an empty script, and trailing unchanged words are implicit.
data Apostrophe : Set where
  ascii curly : Apostrophe

data Spelling : Set where
  unchanged : Spelling
  attach-aux contract-not inverted-negative : Apostrophe → Spelling
  curly-possessive : Spelling

private
  style : List Char → Apostrophe
  style [] = ascii
  style ('’' ∷ _) = curly
  style (_ ∷ cs) = style cs

  bend : List Char → List Char
  bend [] = []
  bend ('\'' ∷ cs) = '’' ∷ cs
  bend (c ∷ cs) = c ∷ bend cs

  mark : Apostrophe → String → String
  mark ascii w = w
  mark curly w = primStringFromList (bend (primStringToList w))

  keep : List Spelling → List Spelling
  keep [] = []
  keep edits@(_ ∷ _) = unchanged ∷ edits

  -- In "Which book doesn't the boy read?", not follows the entire NP
  -- in the expansion. A relative inside that NP can have its own not.
  adverb-subject : AdverbBody → List String
  adverb-subject (adverb-site _ x _ _) = words-of (np-form nominative x)
  adverb-subject (be-site _ _ x) = words-of (np-form nominative x)

  wh-subject : WhBody → List String
  wh-subject b with wh-dependency b
  ... | subject-site _ = []
  ... | object-site _ x _ = words-of (np-form nominative x)

  inverted-subject : (s : Sentence) → ClauseForm s → List String
  inverted-subject (direct-speech _ _ (quote-polar x _ _) _) _ = words-of (np-form nominative x)
  inverted-subject (direct-speech _ _ (quote-query _ b) _) _ = wh-subject b
  inverted-subject (simple x _) (question _) = words-of (np-form nominative x)
  inverted-subject (adverbial-question b) _ = adverb-subject b
  inverted-subject (direct-speech _ _ (quote-adverb _ b) _) _ = adverb-subject b
  inverted-subject (wh-query b) _ = wh-subject b
  inverted-subject (how-question _ _ (fronted-manner x _ _)) _ = words-of (np-form nominative x)
  inverted-subject (how-question _ _ (fronted-object _ x _ _)) _ = words-of (np-form nominative x)
  inverted-subject _ _ = []

  remove-not : List String → List String → List String
  remove-not [] ("not" ∷ rest) = rest
  remove-not (_ ∷ xs) (w ∷ ws) = w ∷ remove-not xs ws
  remove-not _ rest = rest

  changes : List String → List String → List String → List Spelling
  changes subject [] _ = []
  changes subject (_ ∷ _) [] = []
  changes subject (w ∷ ws) (x ∷ xs) with primStringEquality w x
  ... | true = keep (changes subject ws xs)
  ... | false with primStringEquality (primStringFromList (straight (primStringToList w))) x
  ...   | true = curly-possessive ∷ changes subject ws xs
  ...   | false with x | xs | word-parts w [] | style (primStringToList w)
  ...     | "cannot" | _ | _ | p = contract-not p ∷ changes subject ws xs
  ...     | _ | "not" ∷ rest | _ | p = contract-not p ∷ changes subject ws rest
  ...     | _ | y ∷ rest | _ ∷ _ ∷ _ | p = attach-aux p ∷ changes subject ws rest
  ...     | _ | _ | _ | p = inverted-negative p ∷ changes subject ws (remove-not subject xs)

  suffix : String → List Reduction → String
  suffix v [] = " " ++ v
  suffix v (negated _ _ ∷ rs) = suffix v rs
  suffix v (attached short long ∷ rs) with primStringEquality v long
  ... | true = short
  ... | false = suffix v rs

  negative-form : String → List Reduction → String
  negative-form v [] = v ++ " not"
  negative-form v (attached _ _ ∷ rs) = negative-form v rs
  negative-form v (negated short long ∷ rs) with primStringEquality long v
  ... | true = short
  ... | false with primStringEquality (capitalize long) v
  ...   | true = capitalize short
  ...   | false = negative-form v rs

-- A display pair is computed from a tree and its spelling choices.
-- No input text is stored in the analysis.
data Segment : Set where
  plain-word : String → Segment
  contraction : (short full : String) → Segment

private
  apply : List String → List Spelling → List String → List Segment
  apply subject [] [] = []
  apply subject [] (w ∷ ws) = plain-word w ∷ apply subject [] ws
  apply subject (unchanged ∷ edits) (w ∷ ws) = plain-word w ∷ apply subject edits ws
  apply subject (curly-possessive ∷ edits) (w ∷ ws) = plain-word (mark curly w) ∷ apply subject edits ws
  apply subject (attach-aux p ∷ edits) (w ∷ v ∷ ws) =
    contraction (w ++ mark p (suffix v reductions)) (w ++ " " ++ v) ∷ apply subject edits ws
  apply subject (contract-not p ∷ edits) ("cannot" ∷ ws) =
    contraction (mark p (negative-form "can" reductions)) "cannot" ∷ apply subject edits ws
  apply subject (contract-not p ∷ edits) (v ∷ "not" ∷ ws) =
    contraction (mark p (negative-form v reductions)) (v ++ " not") ∷ apply subject edits ws
  apply subject (inverted-negative p ∷ edits) (v ∷ ws) =
    contraction (mark p (negative-form v reductions)) (v ++ " … not") ∷ apply subject edits (remove-not subject ws)
  apply subject (_ ∷ edits) ws = apply subject edits ws

  surface : List Segment → List String
  surface [] = []
  surface (plain-word w ∷ xs) = w ∷ surface xs
  surface (contraction w _ ∷ xs) = w ∷ surface xs

  join : List String → String
  join [] = ""
  join (w ∷ []) = w
  join ("\"" ∷ ws) = "\"" ++ join ws
  join ("“" ∷ ws) = "“" ++ join ws
  join (w ∷ "." ∷ q ∷ []) = w ++ "." ++ q
  join (w ∷ "?" ∷ q ∷ []) = w ++ "?" ++ q
  join (w ∷ "!" ∷ q ∷ []) = w ++ "!" ++ q
  join (w ∷ "." ∷ []) = w ++ "."
  join (w ∷ "?" ∷ []) = w ++ "?"
  join (w ∷ "!" ∷ []) = w ++ "!"
  join (w ∷ "," ∷ ws) = w ++ ", " ++ join ws
  join (w ∷ ws) = w ++ " " ++ join ws

spelling : List String → (s : Sentence) → ClauseForm s → List Spelling
spelling input s f = changes (inverted-subject s f) input (words-of (linearize s f))

segments : (s : Sentence) → ClauseForm s → List Spelling → List Segment
segments s f edits = apply (inverted-subject s f) edits (words-of (linearize s f))

spell-as : (s : Sentence) → ClauseForm s → List Spelling → String
spell-as s f [] = linearize s f
spell-as s f edits = join (surface (segments s f edits))
