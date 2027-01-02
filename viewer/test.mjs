import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import viewer from "./view.mjs";
import chapters from "./examples.mjs";
import Adjectives from "../_build/tree-demo/jAgda.English.Adjectives.mjs";
import M from "../_build/tree-demo/jAgda.English.Morphology.mjs";
import Lexicon from "../_build/tree-demo/jAgda.English.Lexicon.mjs";

const { P, L, mainPattern, view } = viewer;

function unique(sentence, pattern) {
  const [tag, candidates] = P.parse(sentence);
  assert.equal(tag, "analyses", sentence);
  assert.equal(candidates.length, 1, sentence);
  const analysis = candidates[0];
  assert.equal(mainPattern(analysis), pattern, sentence);
  assert.equal(P.reproduce(analysis), sentence);
  return analysis;
}

function labelsOf(tree) {
  return [[tree.name, tree.word], ...tree.children.flatMap(labelsOf)];
}

function checkTree(sentence, pattern, expected) {
  checkLabels(sentence, unique(sentence, pattern), pattern, expected);
}

function checkReading(sentence, index, pattern, expected) {
  const [tag, candidates] = P.parse(sentence);
  assert.equal(tag, "analyses", sentence);
  assert.equal(candidates.length, 2, sentence);
  for (const a of candidates) assert.equal(P.reproduce(a), sentence);
  checkLabels(sentence, candidates[index], pattern, expected);
}

function checkLabels(sentence, analysis, pattern, expected) {
  const tree = view(analysis);
  assert.equal(mainPattern(analysis), pattern, sentence);
  assert.ok(tree.name.endsWith(pattern), sentence);
  const labels = labelsOf(tree);
  for (const [label, word] of expected) {
    assert.ok(
      labels.some(([l, w]) => l === label && w === word),
      sentence + " / " + label,
    );
  }
}

// Exercise failed lookups before the JS engine has warmed up. Words
// from all inflection groups and multi-word entries remain recognizable.
for (const s of [
  "How glorp did John sleep?",
  "Tom came home hungry glorp.",
  "The hungriest boys have been reading glorp.",
  "A more careful teacher hasn't been reading glorp.",
  "The students who had been examined by Mary will glorp.",
]) assert.deepEqual(P.parse(s), ["unknown-word", "glorp"], s);

// C describes the subject, whereas the object of at belongs inside the PP.
checkTree("Mary became a teacher.", "SVC", [
  ["動詞 V", "became"], ["主格補語 C・名詞句", "a teacher"], ["意味上の主語", "Mary"],
]);
checkTree("Did Mary become a teacher?", "SVC", [["前置した定形動詞", "Did"], ["動詞 V", "become"]]);
checkTree("Mary didn't become a teacher.", "SVC", [["助動詞・否定", "did not"], ["動詞 V", "become"]]);
checkTree("They've become teachers.", "SVC", [
  ["完了の助動詞", "have"], ["動詞 V", "become"], ["主格補語 C・名詞句", "teachers"],
]);
checkTree("Mary looks happy.", "SVC", [
  ["動詞 V", "looks"], ["主格補語 C・形容詞", "happy"], ["意味上の主語", "Mary"],
]);
checkTree("Does Mary look happy?", "SVC", [["前置した定形動詞", "Does"], ["動詞 V", "look"]]);
checkTree("Mary does not look happy.", "SVC", [["助動詞・否定", "does not"], ["動詞 V", "look"]]);
checkTree("It looks happy.", "SVC", [["主語 S・人称代名詞", "It"], ["意味上の主語", "it"]]);
checkTree("I think Mary looks happy.", "SVO", [
  ["目的語 O・平叙の補文・SVC", "現在"], ["意味上の主語", "Mary"],
]);
checkTree("John wants to become a teacher.", "SVO", [
  ["動詞 V", "become"], ["主格補語 C・名詞句", "a teacher"], ["意味上の主語", "John"],
]);
checkTree("Who looks happy?", "SVC", [["動詞 V", "looks"], ["意味上の主語", "who"]]);
checkTree("Mary looks at John.", "SV", [
  ["動詞 V", "looks"], ["視線の対象・前置詞句", "at"], ["前置詞の目的語", "John"],
]);
checkTree("John looked at her.", "SV", [["動詞 V", "looked"], ["前置詞の目的語・人称代名詞", "her"]]);
checkTree("Who is Mary looking at?", "SV", [
  ["動詞 V", "looking"], ["視線の対象・前置詞句", "at"], ["前置詞の目的語 の空所", "← who"],
]);
checkTree("The teacher Mary looks at is happy.", "SVC", [
  ["関係節・SV", "現在"], ["前置詞の目的語 の空所", "← The teacher"],
]);

// The location of not is part of the tree. Both placements below try
// preserve the aspect and voice of the selected infinitive.
for (const body of ["leave", "be reading", "have left", "have been reading",
                    "be examined", "be being examined", "have been examined", "have been being examined"]) {
  for (const marker of ["not to", "to not"]) {
    const sentence = "John tried " + marker + " " + body + ".";
    const matrix = view(unique(sentence, "SVO")).children.at(-1);
    assert.deepEqual(matrix.tryNegation, { finite: false, lower: true }, sentence);
    const words = matrix.children.at(-1).children.slice(1).map((n) => n.word);
    assert.equal(words.join(" "), marker + " " + body, sentence);
  }
}
for (const [sentence, finite, lower] of [
  ["John tried not to leave.", false, true],
  ["John did not try to leave.", true, false],
  ["John didn't try not to leave.", true, true],
]) {
  const tree = view(unique(sentence, "SVO"));
  assert.deepEqual(tree.children.at(-1).tryNegation, { finite, lower });
  assert.equal(labelsOf(tree).some(([label]) => label === "不定詞節の否定"), lower, sentence);
}
checkReading("The goal is not to leave.", 0, "SVC", [
  ["動詞 V・be", "is"], ["不定詞節の否定", "not"], ["不定詞の標識", "to"],
]);
checkReading("The goal is not to leave.", 1, "SVC", [
  ["動詞 V・be", "is not"], ["主格補語 C・名詞的用法", "to"],
]);
checkTree("Not to leave is difficult.", "SVC", [["不定詞節の否定", "Not"], ["不定詞の標識", "to"]]);
checkTree("Not reading is fun.", "SVC", [["動名詞節の否定", "Not"], ["動詞 V", "reading"]]);
checkTree("John minds his not leaving.", "SVO", [
  ["意味上の主語・所有格", "his"], ["動名詞節の否定", "not"], ["動詞 V", "leaving"],
]);
checkTree("It is difficult for Mary not to examine herself.", "SVC", [
  ["真主語・不定詞節", "for"], ["意味上の主語", "Mary"], ["不定詞節の否定", "not"], ["再帰目的語 O", "herself ← Mary"],
]);
checkTree("Which book did John try not to read?", "SVO", [
  ["不定詞節の否定", "not"], ["目的語 O の空所", "← which book"],
]);
checkTree("I believe him not to be a teacher.", "SVOC", [
  ["意味上の主語", "him"], ["不定詞節の否定", "not"], ["動詞 V・be", "be"],
]);
for (const [initial, final, pattern, actor] of [
  ["To see Mary, John came home.", "John came home to see Mary.", "SV", "John"],
  ["To learn, Mary reads it.", "Mary reads it to learn.", "SVO", "Mary"],
  ["To examine herself, Mary called John.", "Mary called John to examine herself.", "SVO", "Mary"],
  ["To see Mary, he went home.", "He went home to see Mary.", "SV", "he"],
]) {
  const front = unique(initial, pattern), back = unique(final, pattern);
  assert.deepEqual(front[1], back[1], initial);
  const [purpose, main] = view(front).children;
  assert.equal(purpose.name, "副詞的用法・目的");
  assert.equal(purpose.word, "To");
  assert.equal(purpose.children[0].word, actor);
  assert.equal(main.name, "主節・" + pattern);
  assert.equal(view(back).children.at(-1).children.at(-1).word, "to");
}
for (const sentence of [
  "John told Mary not to examine himself.", "John tried for Mary not to leave.",
  "John tried not to left.", "John tried not to not leave.", "To examine herself, John came home.",
  "To examine, John came home.", "To see Mary, it rained.", "To see Mary, John came home to see Mary.",
]) assert.equal(P.parse(sentence)[0], "rejected", sentence);

// Switching position preserves the tree and the controller. The
// infinitive has its own negation even when the host has an object.
for (const intro of ["in order", "so as"]) {
  for (const neg of ["", "not "]) {
    for (const [matrix, body, pattern, actor] of [
      ["John left", "see Mary", "SV", "John"],
      ["John came home", "be seen", "SV", "John"],
      ["Mary called John", "examine herself", "SVO", "Mary"],
      ["Mary reads it", "learn", "SVO", "Mary"],
    ]) {
      const phrase = intro + " " + neg + "to " + body;
      const initial = unique(L.capitalize(phrase) + ", " + matrix + ".", pattern);
      const final = unique(matrix + " " + phrase + ".", pattern);
      assert.deepEqual(initial[1], final[1], phrase);
      for (const [branch, marker] of [[view(initial).children[0], L.capitalize(intro)],
        [view(final).children.at(-1).children.at(-1), intro]]) {
        assert.equal(branch.name, "副詞的用法・目的");
        assert.equal(branch.word, marker);
        assert.deepEqual(branch.children.slice(0, neg ? 3 : 2).map(n => [n.name, n.word]), [
          ["意味上の主語", actor], ...(neg ? [["不定詞節の否定", "not"]] : []), ["不定詞の標識", "to"],
        ]);
      }
    }
  }
}
for (const link of ["so that", "in order that"]) {
  for (const [body, infl] of [["can see him", "can"], ["could not see him", "could・否定"],
    ["couldn't see him", "could・否定"], ["sees him", "現在"]]) {
    const initial = unique(L.capitalize(link) + " Mary " + body + ", John left.", "SV");
    const final = unique("John left " + link + " Mary " + body + ".", "SV");
    assert.deepEqual(initial[1], final[1], body);
    const [marker, purpose, main] = view(initial).children;
    assert.equal(marker.word, L.capitalize(link));
    assert.deepEqual([purpose.name, purpose.word, purpose.children[0].word, main.children[0].word],
      ["目的の副詞節・SVO", infl, "Mary", "John"]);
    assert.deepEqual(view(final).children.at(-1), purpose);
  }
}
checkTree("I called him in order to tell him that I couldn't go to the party.", "SVO", [
  ["意味上の主語", "I"], ["動詞 V", "tell"], ["否定", "not"],
]);
checkTree("They left in order to examine themselves.", "SV", [
  ["意味上の主語", "they"], ["再帰目的語 O", "themselves ← they"],
]);
const callPurpose = view(unique("I called him so that he could go to the party.", "SVO")).children.at(-1);
assert.deepEqual(labelsOf(callPurpose).slice(0, 2), [["目的の副詞節・SV", "could"], ["主語 S・人称代名詞", "he"]]);
for (const sentence of [
  "John left in order to examine.", "John left in order to rain.", "John left in order to saw Mary.",
  "In order to examine himself, Mary called John.", "Who did John come so as to see?",
  "John left so that Mary could examine.", "John left so that Mary could examines herself.",
  "John left so that Mary could examine himself.", "So that Mary could sleep John left.",
  "They left in order to examine himself.", "Mary left so that John could examine herself.",
]) assert.equal(P.parse(sentence)[0], "rejected", sentence);

// Only the stem inflects. Check the order of siblings as well as the
// round trip, so the tree cannot silently normalize away either order.
for (const [stem, particle, noun] of [
  ["pick", "up", "the book"], ["turn", "on", "the computer"], ["turn", "off", "the computer"],
]) {
  for (const [aux, suffix] of [["can ", ""], ["", "s"], ["", "ed"], ["is ", "ing"], ["has ", "ed"]]) {
    const form = stem + suffix;
    const prefix = "Mary " + aux + form + " ";
    for (const tail of [[particle, noun], [noun, particle], ["it", particle]]) {
      const sentence = prefix + tail.join(" ") + ".";
      const tree = view(unique(sentence, "SVO"));
      const vp = tree.children.find((n) => n.name === "動詞句 VP");
      assert.deepEqual(vp.children.slice(-3).map((n) => n.word), [form, ...tail], sentence);
      const part = vp.children.find((n) => n.name === "句動詞の不変化詞");
      assert.equal(part.particleStem, stem, sentence);
      assert.equal(part.sense, { up: "liftSense", on: "switchOnSense", off: "switchOffSense" }[particle], sentence);
    }
    const invalid = prefix + particle + " it.";
    assert.equal(P.parse(invalid)[1][3][0], "particle-order", invalid);
  }
}
checkTree("Mary picked herself up.", "SVO", [["再帰目的語 O", "herself ← Mary"], ["句動詞の不変化詞", "up"]]);
checkTree("Which book did Mary pick up?", "SVO", [
  ["動詞 V", "pick"], ["目的語 O の空所", "← which book"], ["句動詞の不変化詞", "up"],
]);
checkTree("The book Mary picked up is old.", "SVC", [
  ["関係節・SVO", "過去"], ["目的語 O の空所", "← The book"], ["句動詞の不変化詞", "up"],
]);
checkTree("The book looked at by Mary is old.", "SVC", [
  ["受動で残る前置詞", "at"], ["前置詞の目的語 の空所", "← The book"],
]);
for (const [sentence, expected] of [
  ["The book was picked up by Mary.", [["受動・過去分詞", "picked"], ["句動詞の不変化詞", "up"], ["動作主", "by"]]],
  ["The book was looked at by Mary.", [["受動で残る前置詞", "at"], ["前置詞の目的語 の空所", "← the book"], ["動作主", "by"]]],
  ["John was talked to.", [["受動で残る前置詞", "to"], ["前置詞の目的語 の空所", "← John"]]],
]) {
  const labels = labelsOf(view(unique(sentence, "other")));
  for (const [label, word] of expected)
    assert.ok(labels.some(([l, w]) => l === label && w === word), sentence + " / " + label);
}
for (const sentence of [
  "Mary picked up him.", "Mary turned on them.", "Mary picked up the book up.",
  "Which book did Mary pick it up?", "The book was looked by Mary at.",
  "The book was picked by Mary up.", "Mary looked the book at.",
]) assert.equal(P.parse(sentence)[0], "rejected", sentence);

// Apposition shares one referent. Content and relative clauses can
// have the very same introductory word and a different argument count.
checkTree("My friend John lives here.", "SV", [
  ["主語 S・限定同格", "My friend John"], ["人を表す句・名詞句", "My friend"], ["人を特定する名前", "John"],
]);
checkTree("John, my brother, lives here.", "SV", [
  ["固有名詞", "John"], ["補足・名詞句", "my brother"], ["動詞 V", "lives"],
]);
checkTree("My brother, John, lives here.", "SV", [["補足・名前", "John"]]);
checkTree("Mary, a famous singer, lives here.", "SV", [["補足・名詞句", "a famous singer"]]);
checkTree("Mary saw John, my brother.", "SVO", [["目的語 O・補足同格", "John, my brother"]]);
checkTree("John, my brother, doesn't live here.", "SV", [["動詞 V", "live"]]);
checkReading("The news that Mary left is good.", 0, "SVC", [
  ["名詞の内容節・SV", "過去"], ["接続詞", "that"], ["動詞 V", "left"],
]);
checkReading("The news that Mary left is good.", 1, "SVC", [
  ["関係詞・目的語", "that"], ["目的語 O の空所", "← The news"],
]);
checkTree("The news that Mary heard is good.", "SVC", [["目的語 O の空所", "← The news"]]);
checkTree("The news Mary heard is good.", "SVC", [["関係詞省略・目的語", "∅"]]);
checkTree("The news that Mary heard it is good.", "SVC", [
  ["名詞の内容節・SVO", "過去"], ["目的語 O・人称代名詞", "it"],
]);
checkTree("The fact Mary arrived is good.", "SVC", [["接続詞省略", "∅ (that)"]]);
checkTree("The idea that Mary arrived is good.", "SVC", [["名詞の内容節・SV", "過去"]]);
for (const phrase of ["my friend John", "John, my brother", "Mary, a teacher", "the news that Mary heard"]) {
  assert.deepEqual(viewer.phrases(phrase).map((p) => p.text), [phrase]);
}
assert.deepEqual(viewer.phrases("the news that Mary left").map((p) => p.raw[0]), ["with-content", "relative-np"]);

// The scope of which and the two independent attachment choices are
// recovered from the selected tree, even when the wording is identical.
checkReading("The students, who read the book, passed.", 1, "SV", [
  ["関係節・非制限用法・SVO", "過去"], ["関係詞・主語", "who"],
]);
checkTree("John, whom Mary knows, lives here.", "SV", [
  ["関係詞・目的語", "whom"], ["目的語 O の空所", "← John"],
]);
checkTree("John left, which surprised Mary.", "SV", [
  ["主節・SV", "過去"], ["関係詞・先行する出来事全体", "which"], ["動詞 V", "surprised"],
]);
checkReading("Mary saw the book, which surprised John.", 0, "SVO", [["関係詞・先行する出来事全体", "which"]]);
checkReading("Mary saw the book, which surprised John.", 1, "SVO", [["関係詞・主語", "which"]]);
checkTree("He is not the man that he was.", "SVC", [
  ["関係詞・主格補語 C", "that"], ["動詞 V・be", "was"], ["主格補語 C の空所", "← the man"],
]);
checkTree("He is not the man he was.", "SVC", [
  ["関係詞省略・主格補語 C", "∅"], ["主格補語 C の空所", "← the man"],
]);
checkTree("The house in which John lives is old.", "SVC", [
  ["前置した前置詞句", "in which"], ["動詞 V", "lives"], ["前置詞句 の空所", "← in which"],
]);
checkTree("The house John lives in is old.", "SVC", [
  ["動詞 V", "lives"], ["残置した前置詞", "in"], ["前置詞の目的語 の空所", "← The house"],
]);
checkTree("The house on the roof of which John stood is old.", "SVC", [
  ["前置した前置詞句", "on the roof of which"], ["前置詞の目的語・名詞句", "the roof of which"],
  ["名詞に続く前置詞句", "of"], ["関係詞・前置詞の目的語", "which"],
  ["動詞 V", "stood"], ["前置詞句 の空所", "← on the roof of which"],
]);
checkTree("The man to whom Mary talked is a teacher.", "SVC", [["関係詞・前置詞の目的語", "whom"]]);
checkTree("The man whose brother lives here is a teacher.", "SVC", [["主語 S・所有格の関係詞", "whose brother"]]);
checkTree("The house where John lives is old.", "SVC", [["関係副詞・場所", "where"]]);
checkTree("The day when Mary arrived was good.", "SVC", [["関係副詞・時", "when"]]);

checkTree("The man whose book Mary read is a teacher.", "SVC", [
  ["目的語 O・所有格の関係詞", "whose book"], ["所有者", "← The man"], ["目的語 O の空所", "← whose book"],
]);
checkTree("John, whose book Mary read, lives here.", "SV", [
  ["所有者", "← John"], ["目的語 O の空所", "← whose book"],
]);
checkTree("Mary saw John and Tom.", "SVO", [
  ["目的語 O・名詞句の等位接続", "John and Tom"], ["左の名詞句", "John"], ["等位接続詞", "and"], ["右の名詞句", "Tom"],
]);
checkTree("John and I examine ourselves.", "SVO", [
  ["主語 S・名詞句の等位接続", "John and I"], ["右の名詞句・主格・人称代名詞", "I"],
  ["再帰目的語 O", "ourselves ← John and I"],
]);
checkTree("Mary talked to John and me.", "SV", [
  ["前置詞の目的語・名詞句の等位接続", "John and me"], ["右の名詞句・目的格・人称代名詞", "me"],
]);
checkTree("Do John and Mary sleep?", "SV", [
  ["前置した定形動詞", "Do"], ["主語 S・名詞句の等位接続", "John and Mary"],
]);
assert.deepEqual(labelsOf(view(unique("John and Mary are here.", "other"))), [
  ["平叙文", "現在"], ["主語 S・名詞句の等位接続", "John and Mary"], ["左の名詞句", "John"],
  ["等位接続詞", "and"], ["右の名詞句", "Mary"], ["動詞句 VP", ""], ["動詞 V・be", "are"], ["場所を表す副詞", "here"],
]);
assert.ok(labelsOf(view(unique("Mary persuaded John and Tom to examine themselves.", "other")))
  .some(([l, w]) => l === "再帰目的語 O" && w === "themselves ← John and Tom"));

// The spelling of read permits both a bare infinitive and a finite
// past. Check that the two readings have different constituents.
{
  const text = "Mary saw John and Tom read this book.";
  const [tag, choices] = P.parse(text);
  assert.equal(tag, "analyses");
  assert.deepEqual(choices.map(mainPattern), ["SVOC", "SVO"]);
  assert.deepEqual(choices.map(P.reproduce), [text, text]);
  const [simple, linked] = choices.map(view);
  assert.equal(simple.children[1].children[1].name, "目的語 O・名詞句の等位接続");
  assert.equal(simple.children[1].children[1].word, "John and Tom");
  assert.equal(linked.name, "等位接続");
  assert.equal(linked.children[2].children[0].word, "Tom");
  const verb = (tree) => tree.word === "read" ? tree.form : tree.children.map(verb).find(Boolean);
  assert.deepEqual([verb(simple), verb(linked)], ["bare", "finite"]);
}

// The order of the conjuncts does not decide the person. Either
// number of you survives when the entire subject is already plural.
for (const [a, b, person, self] of [
  ["I", "you", "first", "ourselves"], ["Mary", "I", "first", "ourselves"],
  ["you", "John", "second", "yourselves"], ["Mary", "John", "third", "themselves"],
]) {
  for (const subject of [a + " and " + b, b + " and " + a]) {
    const prefix = L.capitalize(subject) + " examine ";
    const text = prefix + self + ".";
    const [tag, choices] = P.parse(text);
    assert.equal(tag, "analyses", text);
    assert.equal(choices.length, subject.includes("you") ? 2 : 1, text);
    for (const entry of choices) {
      assert.equal(P.reproduce(entry), text);
      const tree = view(entry);
      assert.deepEqual(tree.children[0].joined, { role: "主格", person, reflexive: self });
      assert.equal(tree.children[1].children.at(-1).word, self + " ← " + subject);
    }
    for (const other of ["ourselves", "yourselves", "themselves"])
      if (other !== self) assert.equal(P.parse(prefix + other + ".")[0], "rejected", prefix + other);
  }
}

checkTree("How many old books has Mary read?", "SVO", [
  ["目的語 O・数量の疑問句", "How many old books"], ["個数を尋ねる表現", "How many"],
  ["形容詞", "old"], ["名詞・複数", "books"], ["前置した定形動詞", "has"],
  ["主語 S", "Mary"], ["目的語 O の空所", "← how many old books"],
]);
checkTree("I know how much water Mary drank.", "SVO", [
  ["目的語 O・間接疑問文・SVO", "過去"], ["目的語 O・数量の疑問句", "how much water"],
  ["量を尋ねる表現", "how much"], ["不可算名詞", "water"], ["動詞 V", "drank"],
  ["目的語 O の空所", "← how much water"],
]);
checkTree("How many boys examine themselves?", "SVO", [
  ["主語 S・数量の疑問句", "How many boys"], ["再帰目的語 O", "themselves ← how many boys"],
]);
assert.deepEqual(labelsOf(view(unique("How much water is here?", "other"))), [
  ["直接疑問文", "現在"], ["主語 S・数量の疑問句", "How much water"], ["量を尋ねる表現", "How much"],
  ["不可算名詞", "water"], ["動詞句 VP", ""], ["動詞 V・be", "is"], ["場所を表す副詞", "here"],
]);
checkTree("To how many students did John talk?", "SV", [
  ["前置詞の目的語・数量の疑問句", "how many students"], ["前置詞句 の空所", "← to how many students"],
]);
checkTree("How many students did John talk to?", "SV", [
  ["残置した前置詞", "to"], ["前置詞の目的語 の空所", "← how many students"],
]);
for (const noun of ["people", "deer", "books"])
  unique("How many " + noun + " does Mary know John saw?", "SVO");

// Vary the noun across the lexicon while keeping the overt subject
// singular. Only the subject question should vary the agreement of be.
let quantityHeads = 0;
for (const [c, marker, be, wrongMarker, wrongBe] of [
  ["count", "many", "are", "much", "is"],
  ["mass", "much", "is", "many", "are"],
]) {
  for (const noun of Lexicon.nouns([c])) {
    const head = M["amount-body"]([c])(["plain"])(noun);
    const phrase = marker + " " + head;
    unique(`How ${phrase} ${be} here?`, "other");
    unique(`I know how ${phrase} ${be} here.`, "SVO");
    unique(`How ${phrase} does Mary have?`, "SVO");
    unique(`I know how ${phrase} Mary has.`, "SVO");
    for (const sentence of [
      `How ${phrase} ${wrongBe} here?`, `How ${wrongMarker} ${head} does Mary have?`,
      `How ${phrase} Mary has?`, `I know how ${phrase} does Mary have.`,
    ]) assert.equal(P.parse(sentence)[0], "rejected", sentence);
    quantityHeads++;
  }
}
console.log(`Checked ${quantityHeads} nominal heads in 8 quantity questions each.`);

checkTree("Whose old books did Mary read?", "SVO", [
  ["目的語 O・所有格の疑問句", "Whose old books"], ["所有格", "Whose"],
  ["形容詞", "old"], ["名詞・複数", "books"], ["目的語 O の空所", "← whose old books"],
]);
checkTree("Whose brothers live here?", "SV", [
  ["主語 S・所有格の疑問句", "Whose brothers"], ["動詞 V", "live"],
]);
checkTree("I know whose book Mary read.", "SVO", [
  ["目的語 O・間接疑問文・SVO", "過去"], ["目的語 O の空所", "← whose book"],
]);
checkTree("Whom did John see?", "SVO", [["疑問句・目的語", "Whom"], ["目的語 O の空所", "← whom"]]);
checkTree("To whom did Mary talk?", "SV", [
  ["疑問句・前置した前置詞句", "To whom"], ["前置詞の目的語", "whom"],
  ["前置した定形動詞", "did"], ["動詞 V", "talk"], ["前置詞句 の空所", "← to whom"],
]);
checkTree("Who did Mary talk to?", "SV", [
  ["疑問句・前置詞の目的語", "Who"], ["残置した前置詞", "to"], ["前置詞の目的語 の空所", "← who"],
]);
checkTree("To whose brother did Mary talk?", "SV", [
  ["前置詞の目的語・所有格の疑問句", "whose brother"], ["前置詞句 の空所", "← to whose brother"],
]);
checkTree("On the roof of which house did John stand?", "SV", [
  ["前置詞の目的語・名詞句", "the roof of which house"], ["名詞に続く前置詞句", "of"], ["前置詞の目的語", "which house"],
  ["前置詞句 の空所", "← on the roof of which house"],
]);
checkTree("I know to whom Mary talked.", "SVO", [
  ["目的語 O・間接疑問文・SV", "過去"], ["動詞 V", "talked"], ["前置詞句 の空所", "← to whom"],
]);

// Keep the verb fixed while moving its selected preposition.
// Only the direct questions invert. No form gets a second preposition.
for (const [prep, object, verb, past] of [
  ["to", "which house", "go", "went"],
  ["to", "whom", "talk", "talked"],
  ["on", "which chair", "sit", "sat"],
  ["in", "what", "swim", "swam"],
  ["in", "which house", "live", "lived"],
  ["on", "whose chair", "stand", "stood"],
  ["at", "whose books", "look", "looked"],
]) {
  const pp = prep + " " + object;
  const stranded = object === "whom" ? "who" : object;
  const direct = L.capitalize(pp) + " did Mary " + verb;
  checkTree(direct + "?", "SV", [["前置詞句 の空所", "← " + pp], ["動詞 V", verb]]);
  checkTree(L.capitalize(stranded) + " did Mary " + verb + " " + prep + "?", "SV",
    [["前置詞の目的語 の空所", "← " + stranded], ["動詞 V", verb]]);
  checkTree("I know " + pp + " Mary " + past + ".", "SVO", [["動詞 V", past], ["前置詞句 の空所", "← " + pp]]);
  checkTree("I know " + stranded + " Mary " + past + " " + prep + ".", "SVO",
    [["前置詞の目的語 の空所", "← " + stranded]]);
  assert.equal(P.parse(direct + " " + prep + "?")[0], "rejected", direct);
  assert.equal(P.parse(L.capitalize(pp) + " Mary " + past + "?")[0], "rejected", pp);
  assert.equal(P.parse("I know " + pp + " did Mary " + verb + ".")[0], "rejected", pp);
}

function attachments(sentence) {
  const nodes = (tree) => [tree, ...tree.children.flatMap(nodes)];
  return P.parse(sentence)[1].map((a) => {
    assert.equal(P.reproduce(a), sentence);
    const all = nodes(view(a));
    return [all.find((n) => n.relativeTarget).relativeTarget, all.find((n) => n.placeSite).placeSite];
  });
}
assert.deepEqual(attachments("I talked to the sister of the teacher who lives here."), [
  ["the sister", "here → talked to"], ["the sister", "here → lives"],
  ["the teacher", "here → talked to"], ["the teacher", "here → lives"],
]);
assert.deepEqual(attachments("I talked to the sisters of the teacher who live here."), [
  ["the sisters", "here → talked to"], ["the sisters", "here → live"],
]);
assert.deepEqual(attachments("I talked to the sisters of the teacher who lives here."), [
  ["the teacher", "here → talked to"], ["the teacher", "here → lives"],
]);

// The same unit can occur inside a selected argument or a modifier.
checkTree("Mary reads a book every day.", "SVO", [
  ["目的語 O・名詞句", "a book"], ["副詞的目的格・頻度", "every day"],
]);
checkReading("Mary reads every day.", 0, "SV", [["副詞的目的格・頻度", "every day"]]);
checkReading("Mary reads every day.", 1, "SVO", [["目的語 O・名詞句", "every day"]]);
checkTree("Which book does Mary read every day?", "SVO", [
  ["目的語 O の空所", "← which book"], ["副詞的目的格・頻度", "every day"],
]);
checkTree("John slept three hours.", "SV", [
  ["副詞的目的格・期間", "three hours"], ["数詞", "three"], ["単位・複数", "hours"],
]);
checkTree("John slept for three hours.", "SV", [
  ["前置詞句・期間", "for three hours"], ["前置詞の目的語・数量句", "three hours"],
]);
checkTree("John walked three miles every day.", "SV", [
  ["副詞的目的格・距離", "three miles"], ["副詞的目的格・頻度", "every day"],
]);
checkTree("John ran ten meters.", "SV", [["副詞的目的格・距離", "ten meters"]]);
checkTree("The book cost one dollar.", "SVO", [
  ["動詞 V", "cost"], ["目的語 O・価格の数量補語", "one dollar"], ["単位・単数", "dollar"],
]);
checkTree("The river is ten meters wide.", "SVC", [
  ["程度を表す数量", "ten meters"], ["形容詞", "wide"],
]);
checkTree("John is two meters taller than Mary is.", "SVC", [
  ["差を表す数量", "two meters"], ["比較級", "taller"], ["比較節に残る be", "is"],
]);
checkTree("Mary examines every day.", "SVO", [["目的語 O・名詞句", "every day"]]);
checkTree("Which book does Mary examine for three hours?", "SVO", [
  ["目的語 O の空所", "← which book"], ["前置詞句・期間", "for three hours"],
]);
checkTree("The river is one meter wider than the street.", "SVC", [
  ["差を表す数量", "one meter"], ["比較級", "wider"], ["比較対象・名詞句", "the street"],
]);
const numerals = ["one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten"];
const units = { hour: "時間", day: "時間", year: "時間", mile: "長さ", meter: "長さ", dollar: "金額" };
for (const [unit, dimension] of Object.entries(units)) {
  for (const n of numerals) {
    const s = n + " " + unit, correct = n === "one" ? s : s + "s", wrong = n === "one" ? s + "s" : s;
    assert.deepEqual(viewer.phrases(correct).map((p) => [p.tree.name, p.text]), [["数量句・" + dimension, correct]]);
    assert.deepEqual(viewer.phrases(wrong), [], wrong);
  }
}
assert.deepEqual(viewer.phrases("ten dollars wide"), []);
assert.equal(viewer.phrases("an hour")[0].tree.name, "名詞句");
console.log(`Checked ${numerals.length} numerals with ${Object.keys(units).length} units in both numbers.`);

// Commands keep the implicit subject and select a bare VP, including
// be. Changing punctuation or spelling preserves argument structure.
let commandChecks = 0;
for (const [body, pattern] of [
  ["leave", "SV"], ["be late", "SVC"], ["read this book", "SVO"],
  ["give Mary a book", "SVOO"], ["call him Ben", "SVOC"], ["be examined by Mary", "other"],
]) {
  for (const polite of ["", "please "]) {
    for (const neg of ["", "do not ", "don't ", "don’t "]) {
      const full = L.capitalize(polite + (neg ? "do not " : "") + body);
      const input = L.capitalize(polite + neg + body);
      const trees = [".", "!"].map((end) => {
        const [tag, analyses] = P.parse(input + end);
        assert.equal(tag, "analyses", input);
        assert.equal(analyses.length, 2, input);
        for (const [index, a] of analyses.entries()) {
          assert.equal(mainPattern(a), pattern, input);
          assert.equal(P.reproduce(a), input + end);
          assert.equal(viewer.spellings(a).expanded, full + end);
          const tree = view(a);
          assert.deepEqual(tree.command, { number: index ? "複数" : "単数", negative: !!neg });
          assert.equal(tree.children.at(-2).word, "you");
          assert.equal(tree.children.at(-2).kind, "implicit");
          const vp = tree.children.at(-1).children;
          if (neg) assert.deepEqual(vp.slice(0, 2).map(n => n.word), [polite ? "do" : "Do", "not"]);
          assert.equal(vp[neg ? 2 : 0].word, (polite || neg ? body : L.capitalize(body)).split(" ")[0]);
        }
        commandChecks++;
        return analyses.map(a => a[1]);
      });
      assert.deepEqual(trees[0], trees[1], input);
    }
  }
}
console.log(`Checked ${commandChecks} commands in both numbers.`);
checkTree("Examine yourself.", "SVO", [["再帰目的語 O", "yourself ← you"]]);
checkTree("Please don’t examine yourselves!", "SVO", [
  ["依頼の表現", "Please"], ["命令文の助動詞", "do"], ["再帰目的語 O", "yourselves ← you"],
]);
checkReading("Don't pick it up.", 0, "SVO", [["動詞 V", "pick"], ["句動詞の不変化詞", "up"]]);
checkReading("Don't be late!", 1, "SVC", [
  ["命令文の助動詞", "Do"], ["命令文の否定", "not"], ["動詞 V・be", "be"], ["主格補語 C・形容詞", "late"],
]);
for (const a of P.parse("Don't you leave?")[1]) assert.equal(view(a).name, "疑問文・SV");
for (const s of [
  "Leave?", "Please can leave.", "Don't not leave.", "Please do not be is late.", "Don't examine.",
  "Don't examine himself.", 'Mary told John, "Do not examine himself."',
  'Mary told the boys, "Don\'t examine yourself."', 'Mary told John, "Don\'t leave?"',
  "Mary told John don't leave.", "Mary told John not to examine yourself.",
]) assert.equal(P.parse(s)[0], "rejected", s);

// Quoted clauses keep their own word order and deictic center.
for (const [input, expected] of [
  ['Mary said, "I am happy."', [["発話者を指す", "Mary"], ["引用・平叙文・SVC", "現在"]]],
  ['Mary asked, "Did John leave?"', [["前置した定形動詞", "Did"], ["引用の終わり", '?"']]],
  ['Mary asked, "Which book did John read?"', [["疑問句・目的語", "Which book"], ["目的語 O の空所", "← which book"]]],
  ['John asked, "To whom did Mary talk?"', [["前置詞句 の空所", "← to whom"]]],
  ['Mary asked, "Where does John live?"', [
    ["引用・直接疑問文・SV", "現在"], ["疑問副詞・場所", "Where"], ["前置した定形動詞", "does"],
  ]],
  ['Mary told John, "Leave."', [["意味上の主語", "John"], ["動詞 V", "Leave"]]],
  ['Mary told John, "Don\'t leave."', [["引用・命令・SV", "否定"], ["命令文の助動詞", "Do"], ["動詞 V", "leave"]]],
  ['Mary told John, "Don\'t examine yourself."', [["再帰目的語 O", "yourself ← John"]]],
  ['Mary told the boys, "Examine yourselves."', [["再帰目的語 O", "yourselves ← the boys"]]],
  ["Mary asked John, “Please don’t leave!”", [
    ["引用・依頼・SV", "否定"], ["命令文の否定", "not"], ["意味上の主語", "John"], ["引用の終わり", "!”"],
  ]],
  ['Mary asked John, "Please leave!"', [["依頼の表現", "Please"], ["意味上の主語", "John"]]],
  ['Mary said, “I’m here now.”', [["場所を表す副詞", "here"], ["時を表す副詞", "now"], ["引用の終わり", ".”"]]],
]) {
  const tree = view(unique(input, "other"));
  assert.equal(tree.name, "直接話法");
  const labels = labelsOf(tree);
  for (const [name, word] of expected)
    assert.ok(labels.some(([l, w]) => l === name && w === word), input + " / " + name);
}
assert.equal(viewer.spellings(unique("Mary asked John, “Please don’t leave!”", "other")).expanded,
  "Mary asked John, “Please do not leave!”");
for (const verb of ["asked", "told"]) {
  const c = view(unique("Mary " + verb + " John not to examine himself.", "other")).children.at(-1).children.at(-1);
  assert.equal(c.reportedDirective, "not-to");
  assert.deepEqual(c.children.map(n => n.word), ["John", "not", "to", "examine", "himself ← John"]);
}
const motionPurpose = view(unique("John came to call Mary.", "SV")).children.at(-1).children.at(-1);
assert.equal(motionPurpose.host, "comeSense");
const addressed = P.parse('Mary said to John, "I see you."')[1];
assert.equal(addressed.length, 2);
for (const a of addressed) {
  const labels = labelsOf(view(a));
  assert.ok(labels.some(([l, w]) => l === "発話者を指す" && w === "Mary"));
  assert.ok(labels.some(([l, w]) => l === "聞き手を指す" && w === "John"));
}
function reportOf(sentence) {
  return view(unique(sentence, "SVO")).children.at(-1).report;
}
assert.deepEqual(reportOf("Mary said she was happy."), [
  { use: "backshift", original: "現在", reported: "過去" },
  { use: "retained", original: "過去", reported: "過去" },
]);
assert.equal(reportOf("Mary said that she is happy.")[0].use, "still-current");
assert.deepEqual(reportOf("Mary asked whether John had left.").map((r) => r.original),
  ["現在・完了", "過去", "過去・完了"]);
assert.deepEqual(P.parse("Mary said that she was there then.")[1].map((a) => view(a).children.at(-1).timeSite),
  ["報告の時", "内容の時"]);
checkTree("Mary asked whether John had left.", "SVO", [
  ["接続詞", "whether"], ["主語 S", "John"], ["完了の助動詞", "had"], ["動詞 V", "left"],
]);
checkTree("Mary told John she was happy.", "SVOO", [
  ["間接目的語 O₁・伝える相手", "John"], ["接続詞省略", "∅ (that)"],
]);
for (const [target, label, word] of [
  ["", "電話の相手", "未指定"], [" him", "目的語 O・電話の相手・人称代名詞", "him"], [" Mary", "目的語 O・電話の相手", "Mary"],
]) {
  const sentence = "I called" + target + " to tell him that I couldn't go to the party.";
  const tree = view(unique(sentence, target ? "SVO" : "SV"));
  const [, callee, purpose] = tree.children.at(-1).children;
  assert.deepEqual([callee.name, callee.word], [label, word]);
  assert.equal(purpose.name, "副詞的用法・目的");
  assert.equal(purpose.host, "phoneSense");
  assert.equal(purpose.hasTarget, Boolean(target));
  const labels = labelsOf(purpose);
  for (const [name, text] of [
    ["意味上の主語", "I"], ["間接目的語 O₁・伝える相手・人称代名詞", "him"],
    ["法助動詞", "could"], ["否定", "not"], ["動詞 V", "go"], ["行き先", "to"], ["名詞・単数", "party"],
  ]) assert.ok(labels.some(([l, w]) => l === name && w === text), sentence + " / " + name);
  assert.ok(!labelsOf(tree).some(([l]) => l.includes("空所")));
}
assert.ok(labelsOf(view(unique("I told him to go.", "other"))).some(([l, w]) => l === "意味上の主語" && w === "him"));

// A demonstrative before a mass noun allows a phone frame as well as naming.
checkReading("They call this water.", 0, "SVO", [["目的語 O・電話の相手・名詞句", "this water"]]);
checkReading("They call this water.", 1, "SVOC", [
  ["目的語 O・指示代名詞・単数", "this"], ["目的格補語 C・名詞句", "water"],
]);

// Each use shares its lemma's five spellings. Adding a purpose phrase
// must leave the main verb, its arguments and its pattern intact.
const verbEntries = [
  [["call", "calls", "called", "calling", "called"],
    [["SV", "", "phoneSense"], ["SVO", " John", "phoneSense"], ["SVOC", " John Ben", "nameSense", false]]],
  [["leave", "leaves", "left", "leaving", "left"], [["SV", "", "leaveSense"], ["SVO", " it", "leaveSense"]]],
  [["read", "reads", "read", "reading", "read"], [["SV", "", "readSense"], ["SVO", " it", "readSense"]]],
  [["drink", "drinks", "drank", "drinking", "drunk"],
    [["SV", "", "drinkSense", false], ["SVO", " water", "drinkSense", false]]],
  [["arrive", "arrives", "arrived", "arriving", "arrived"], [["SV", "", "arriveSense"]]],
  [["come", "comes", "came", "coming", "come"], [["SV", "", "comeSense"]]],
  [["go", "goes", "went", "going", "gone"], [["SV", "", "goSense"]]],
];
let useChecks = 0;
for (const [forms, uses] of verbEntries) {
  for (const [pattern, objects, sense, allowsPurpose = true] of uses) {
    for (const [i, prefix] of ["can ", "", "", "is ", "has "].entries()) {
      const text = "Mary " + prefix + forms[i] + objects;
      const vp = (ending) => view(unique(text + ending, pattern)).children.at(-1).children;
      const plain = vp(".");
      const verb = plain.find((n) => n.name === "動詞 V");
      assert.deepEqual([verb.word, verb.sense], [forms[i], sense], text);
      useChecks++;
      if (!allowsPurpose) continue;
      const modified = vp(" to learn.");
      assert.deepEqual(modified.slice(0, -1), plain, text);
      const purpose = modified.at(-1);
      assert.deepEqual([purpose.name, purpose.host, purpose.children[0].word],
        ["副詞的用法・目的", sense, "Mary"], text);
      useChecks++;
    }
  }
}
console.log(`Checked ${useChecks} verb uses with and without purpose adjuncts.`);

checkTree("Tom left his office to see Mary.", "SVO", [
  ["目的語 O・名詞句", "his office"], ["意味上の主語", "Tom"], ["目的語 O", "Mary"],
]);
checkReading("Mary reads a book to learn.", 0, "SVO", [
  ["副詞的用法・目的", "to"], ["意味上の主語", "Mary"],
]);
checkReading("Mary reads a book to learn.", 1, "SVO", [
  ["形容詞的用法・名詞が主語", "to"], ["意味上の主語", "a book"],
]);
checkTree("Mary reads a book in order to learn.", "SVO", [
  ["副詞的用法・目的", "in order"], ["意味上の主語", "Mary"], ["不定詞の標識", "to"],
]);

// The outer NP role and the dependency inside it vary independently.
checkTree("Whoever comes first wins.", "SV", [
  ["主語 S・自由関係節・SV", "現在"], ["複合関係詞・節内の主語", "Whoever"],
  ["動詞 V", "comes"], ["順序を表す副詞", "first"], ["動詞 V", "wins"],
]);
checkTree("Whoever Mary sees wins.", "SV", [
  ["主語 S・自由関係節・SVO", "現在"], ["複合関係詞・節内の目的語", "Whoever"],
  ["目的語 O の空所", "← whoever"],
]);
checkTree("I thank whoever wins.", "SVO", [
  ["目的語 O・自由関係節・SV", "現在"], ["複合関係詞・節内の主語", "whoever"],
]);
checkTree("Whoever John talks to wins.", "SV", [
  ["複合関係詞・節内の前置詞の目的語", "Whoever"], ["前置詞の目的語 の空所", "← whoever"],
]);
for (const [idx, number] of ["単数", "複数"].entries()) {
  checkReading("I will read whatever you recommend.", idx, "SVO", [
    ["目的語 O・自由関係節・SVO", "現在"], ["複合関係詞・節内の目的語", "whatever"],
    ["主語 S・人称代名詞・" + number, "you"], ["目的語 O の空所", "← whatever"],
  ]);
  checkReading("I will read whichever book you choose.", idx, "SVO", [
    ["限定詞", "whichever"], ["名詞・単数", "book"], ["主語 S・人称代名詞・" + number, "you"],
    ["目的語 O の空所", "← whichever book"],
  ]);
}
checkTree("Whichever old books Mary chooses are red.", "SVC", [
  ["名詞・複数", "books"], ["形容詞", "old"], ["動詞 V・be", "are"],
]);
for (const phrase of ["whoever comes first", "whatever Mary recommends", "whichever book Mary chooses"]) {
  const [result] = viewer.phrases(phrase);
  assert.equal(result.text, phrase);
  assert.ok(result.tree.name.startsWith("自由関係節"));
}
assert.deepEqual(viewer.phrases("no matter what happens"), []);

for (const marker of ["Whatever", "No matter what"]) {
  const t = view(unique(marker + " happens, I will stay.", "SV"));
  assert.deepEqual(t.children.map((c) => c.name), ["譲歩節・SV", "主節・SV"]);
  assert.equal(t.children[1].word, "will");
  assert.equal(t.children[0].children[0].word, marker === "Whatever" ? marker : "No matter");
}
for (const [ever, base, role, subject, verb] of [
  ["Whenever", "when", "時", "Mary", "leaves"],
  ["Wherever", "where", "場所", "he", "goes"],
  ["However", "how", "様態", "she", "reads"],
]) {
  const clause = subject + " " + verb;
  for (const [sentence, position] of [
    [ever + " " + clause + ", I will stay.", 0],
    ["I will stay " + ever.toLowerCase() + " " + clause + ".", 1],
    ["I will stay, " + ever.toLowerCase() + " " + clause + ".", 1],
    ["No matter " + base + " " + clause + ", I will stay.", 0],
  ]) {
    const part = view(unique(sentence, "SV")).children[position];
    const bare = sentence.startsWith("No matter");
    assert.equal(part.name, (bare ? "譲歩節・" : "副詞節・") + role + "・SV");
    assert.deepEqual(part.everReadings.map(([name]) => name),
      bare ? ["concessive"] : ["by-circumstance", "concessive"]);
  }
}
for (const marker of ["However", "No matter how"]) {
  const input = marker + " difficult a problem he faces, he never gives up.";
  checkTree(input, "SV", [
    ["譲歩節・程度・SVO", "現在"], ["程度副詞・冠詞の前", marker === "However" ? marker : "how"],
    ["形容詞", "difficult"], ["冠詞", "a"], ["名詞・単数", "problem"],
    ["目的語 O の空所", "← a difficult problem"], ["頻度の副詞", "never"], ["動詞 V", "gives up"],
  ]);
}
checkTree("He never gives up, however difficult a problem he faces.", "SV", [
  ["頻度の副詞", "never"], ["前置した目的語 O", "however difficult a problem"],
]);
checkTree("However carefully she reads, she never gives up.", "SV", [
  ["程度副詞の however", "However"], ["様態副詞", "carefully"], ["頻度の副詞", "never"],
]);

// The direct and embedded orders differ even with the same wh phrase.
// A complete VP is still required, including its object when selected.
for (const [phrase, role, direct, embedded, pattern] of [
  ["where", "疑問副詞・場所", "does John live", "John lives", "SV"],
  ["when", "疑問副詞・時", "did Mary arrive", "Mary arrived", "SV"],
  ["why", "疑問副詞・理由", "did John leave", "John left", "SV"],
  ["how", "疑問副詞・様態", "does Mary read this book", "Mary reads this book", "SVO"],
  ["how long", "疑問句・期間", "did John walk", "John walked", "SV"],
  ["how far", "疑問句・距離", "did John walk", "John walked", "SV"],
]) {
  const first = L.capitalize(phrase);
  const directTree = view(unique(first + " " + direct + "?", pattern));
  assert.deepEqual(directTree.children.slice(0, 3).map((n) => n.word), [first, ...direct.split(" ").slice(0, 2)]);
  assert.equal(directTree.children[0].name, role);
  const indirect = "I know " + phrase + " " + embedded + ".";
  checkTree(indirect, "SVO", [[role, phrase], ["動詞 V", embedded.split(" ")[1]]]);
  assert.ok(!labelsOf(view(unique(indirect, "SVO"))).some(([l]) => l.startsWith("前置した")));
  assert.equal(P.parse(first + " " + embedded + "?")[0], "rejected", phrase);
  assert.equal(P.parse("I know " + phrase + " " + direct + ".")[0], "rejected", phrase);
}
checkTree("Does Mary know where John lives?", "SVO", [
  ["前置した定形動詞", "Does"], ["目的語 O・間接疑問文・SV", "現在"], ["場所の対応先", "← where"],
]);
checkTree("Where did Mary read the book?", "SVO", [
  ["目的語 O・名詞句", "the book"], ["場所の対応先", "← where"],
]);
checkTree("How long has it been raining?", "SV", [
  ["主語 S（天候の it）", "it"], ["動詞 V", "raining"], ["期間の対応先", "← how long"],
]);
checkTree("How far do they walk every day?", "SV", [
  ["距離の対応先", "← how far"], ["副詞的目的格・頻度", "every day"],
]);
checkTree("Mary asked where John lived.", "SVO", [
  ["目的語 O・間接疑問文・SV", "過去"], ["動詞 V", "lived"],
]);
for (const [sentence, words] of [
  ["Where is John?", ["Where", "is", "John", "← where"]],
  ["When is the party?", ["When", "is", "the party", "← when"]],
  ["How is Mary?", ["How", "is", "Mary", "← how"]],
]) assert.deepEqual(view(unique(sentence, "other")).children.map((n) => n.word), words);
checkTree("I know where John is.", "SVO", [["動詞 V・be", "is"], ["場所を表す補語", "← where"]]);

// An exclamation and a direct how question share the fronted phrase.
// The remaining words give away the clause type.
for (const end of ["!", "."]) {
  const s = "What a good book it is" + end;
  const t = view(unique(s, "SVC"));
  assert.equal(t.name, "感嘆文・SVC");
  assert.deepEqual(t.children.map((n) => n.word), ["What a good book", "it", "is", "← a good book"]);
}
for (const [order, mark, label] of [["it is", "!", "感嘆文"], ["is it", "?", "直接疑問文"]]) {
  const t = view(unique("How difficult a problem " + order + mark, "SVC"));
  assert.equal(t.name, label + "・SVC");
  assert.deepEqual(t.children.map((n) => n.word), ["How difficult a problem", ...order.split(" "), "← a difficult problem"]);
}
checkTree("How good this book is!", "SVC", [
  ["前置した補語 C・形容詞句", "How good"], ["主格補語 C の対応先", "← good"],
]);
checkTree("What a good book Mary reads!", "SVO", [
  ["前置した目的語 O", "What a good book"], ["目的語 O の空所", "← a good book"],
]);
checkTree("How difficult a problem does John examine?", "SVO", [
  ["前置した目的語 O", "How difficult a problem"], ["目的語 O の空所", "← a difficult problem"],
]);
checkTree("How carefully she reads!", "SV", [
  ["前置した様態副詞句", "How carefully"], ["様態副詞", "carefully"], ["動詞 V", "reads"],
]);
checkTree("How carefully does she read?", "SV", [
  ["前置した定形動詞", "does"], ["動詞 V", "read"],
]);
checkTree("I know how difficult it is.", "SVO", [
  ["目的語 O・間接疑問文・SVC", "現在"], ["前置した補語 C・形容詞句", "how difficult"],
]);
for (const [sentence, label, word] of [
  ["What beautiful flowers!", "名詞・複数", "flowers"],
  ["What good news!", "不可算名詞", "news"],
  ["What an old book!", "冠詞", "an"],
  ["How beautiful!", "形容詞", "beautiful"],
]) {
  const t = view(unique(sentence, "other"));
  assert.equal(t.name, "感嘆表現");
  assert.equal(t.word + "!", sentence);
  assert.ok(t.children.some((n) => n.name === label && n.word === word));
  assert.ok(t.children.every((n) => !n.name.includes("主語")));
}

// Exercise every contraction entry with both apostrophes. The expanded
// inputs must recover precisely the same trees and inflections.
const shortForms = [
  ["Where's John?", "Where is John?"],
  ["Where's John been?", "Where has John been?"],
  ["Why didn't John leave?", "Why did John not leave?"],
  ["Why doesn't Mary look happy?", "Why does Mary not look happy?"],
  ["Whatever happens, I'll stay.", "Whatever happens, I will stay."],
  ["I'll read whatever Mary recommends.", "I will read whatever Mary recommends."],
  ["I will read whatever she's recommended.", "I will read whatever she has recommended."],
  ["I will read whatever she doesn't recommend.", "I will read whatever she does not recommend."],
  ["How carefully she's reading this book!", "How carefully she is reading this book!"],
  ["How carefully doesn't she read?", "How carefully does she not read?"],
  ["I've never seen such a thing.", "I have never seen such a thing."],
  ["It's John who reads the book.", "It is John who reads the book."],
  ["It wasn't Mary that John saw.", "It was not Mary that John saw."],
  ["I'm tired.", "I am tired."],
  ["It's easy to read the book.", "It is easy to read the book."],
  ["It's clear that he's a teacher.", "It is clear that he is a teacher."],
  ["We're happy.", "We are happy."],
  ["I'll read this book.", "I will read this book."],
  ["I've read this book.", "I have read this book."],
  ["I'd left.", "I had left."],
  ["I'd leave.", "I would leave."],
  ["I'd have left.", "I would have left."],
  ["If he'd left, she'd have left.", "If he had left, she would have left."],
  ["If Mary weren't tired, she'd leave.", "If Mary were not tired, she would leave."],
  ["If Mary hadn't left, John wouldn't have left.", "If Mary had not left, John would not have left."],
  [`Mary said, "I'm happy."`, 'Mary said, "I am happy."'],
  [`Mary asked, "Didn't John leave?"`, 'Mary asked, "Did John not leave?"'],
  [`Mary asked, “Which book didn't John read?”`, 'Mary asked, “Which book did John not read?”'],
  ["I called him to tell him that I couldn't go to the party.", "I called him to tell him that I could not go to the party."],
  ["Mary said she'd leave.", "Mary said she would leave."],
  ["He's happy.", "He is happy."],
  ["He's reading a book.", "He is reading a book."],
  ["He's read this book.", "He has read this book."],
  ["He's been examined by Mary.", "He has been examined by Mary."],
  ["He's left his office tired.", "He has left his office tired."],
  ["The boy's happy.", "The boy is happy."],
  ["Who's read this book?", "Who has read this book?"],
  ["She isn't happy.", "She is not happy."],
  ["Aren't I tired?", "Am I not tired?"],
  ["They aren't happy.", "They are not happy."],
  ["He wasn't reading a book.", "He was not reading a book."],
  ["They weren't happy.", "They were not happy."],
  ["We don't read this book.", "We do not read this book."],
  ["John doesn't read it.", "John does not read it."],
  ["Didn't she read this book?", "Did she not read this book?"],
  ["We haven't read this book.", "We have not read this book."],
  ["He hasn't read this book.", "He has not read this book."],
  ["He hadn't read this book.", "He had not read this book."],
  ["He can't read it.", "He cannot read it."],
  ["Can't he read it?", "Can he not read it?"],
  ["She couldn't read it.", "She could not read it."],
  ["He won't read it.", "He will not read it."],
  ["Wouldn't he read it?", "Would he not read it?"],
  ["They mightn't read it.", "They might not read it."],
  ["Mary mustn't leave.", "Mary must not leave."],
  ["I shan't leave.", "I shall not leave."],
  ["Shouldn't Mary have left?", "Should Mary not have left?"],
  ["Oughtn't Mary to leave?", "Ought Mary not to leave?"],
  ["Mary needn't have left.", "Mary need not have left."],
  ["Daren't they leave?", "Dare they not leave?"],
  ["She won't have to leave.", "She will not have to leave."],
  ["He's not happy.", "He is not happy."],
  ["To whom didn't Mary talk?", "To whom did Mary not talk?"],
  ["Who doesn't read this book?", "Who does not read this book?"],
  ["Which book doesn't John read?", "Which book does John not read?"],
  ["Aren't the boys who don't read books tired?", "Are the boys who do not read books not tired?"],
  ["Mary knows he's read this book.", "Mary knows he has read this book."],
  ["If he's tired, he'll go home.", "If he is tired, he will go home."],
  ["John's office isn't old.", "John's office is not old."],
];
for (const [short, full] of shortForms) {
  const [tag, fullAnalyses] = P.parse(full);
  assert.equal(tag, "analyses", full);
  assert.equal(fullAnalyses.length, 1, full);
  for (const input of [short, short.replaceAll("'", "’")]) {
    const [result, analyses] = P.parse(input);
    assert.equal(result, "analyses", input);
    assert.deepEqual(analyses.map(P.expanded), fullAnalyses, input);
    const a = analyses[0];
    const spelling = viewer.spellings(a);
    assert.equal(spelling.original, input);
    assert.equal(spelling.expanded, full);
    assert.ok(spelling.changes.length, input);
    assert.deepEqual(view(a), view(fullAnalyses[0]), input);
  }
}
console.log(`Checked ${shortForms.length} expansions with both apostrophes.`);

for (const q of ["'", "’"]) {
  const input = `I${q}d read the book.`;
  const [tag, readings] = P.parse(input);
  assert.equal(tag, "analyses");
  assert.deepEqual(readings.map(P.reproduce), [input, input]);
  const expansions = ["I had read the book.", "I would read the book."];
  assert.deepEqual(readings.map((a) => viewer.spellings(a).expanded), expansions);
  assert.deepEqual(readings.map(P.expanded), expansions.map((s) => unique(s, "SVO")));
  assert.deepEqual(readings.map((a) => view(a).children.at(-1).children[1].form), ["participle", "bare"]);

  const sentence = `If I were you, I${q}d leave.`;
  const [ifTag, choices] = P.parse(sentence);
  assert.equal(ifTag, "analyses");
  assert.deepEqual(choices.map(P.reproduce), [sentence, sentence]);
  assert.deepEqual(choices.map((a) => labelsOf(view(a)).find(([, w]) => w === "you")[0]),
    ["主格補語 C・人称代名詞・単数", "主格補語 C・人称代名詞・複数"]);
  for (const a of choices) {
    assert.equal(viewer.spellings(a).expanded, "If I were you, I would leave.");
    assert.ok(labelsOf(view(a)).some(([name, w]) => name === "仮定法の be" && w === "were"));
  }
}

const [leftTag, left] = P.parse("He's left.");
assert.equal(leftTag, "analyses");
assert.deepEqual(left.map((a) => viewer.spellings(a).changes), [[["He's", "He is"]], [["He's", "He has"]]]);
assert.deepEqual(left.map(P.reproduce), ["He's left.", "He's left."]);
assert.deepEqual(left.map((a) => viewer.spellings(a).expanded), ["He is left.", "He has left."]);
assert.deepEqual(viewer.spellings(unique("John’s reading books is fun.", "SVC")), {
  original: "John’s reading books is fun.",
  expanded: "John's reading books is fun.",
  changes: [],
  possessive: true,
});
assert.deepEqual(viewer.spellings(unique("Can't John read the book Mary’s written?", "SVO")).changes,
  [["Can't", "Can … not"], ["Mary’s", "Mary has"]]);
// Both orders express the same proposition. Only the initial adverb
// triggers auxiliary inversion, with no request reading for can.
const frequencyChains = [
  ["SV", "Mary _ leaves", "does Mary leave"],
  ["SV", "Mary _ left", "did Mary leave"],
  ["SVC", "Mary is _ tired", "is Mary tired"],
  ["SV", "Mary has _ left", "has Mary left"],
  ["SVO", "Mary is _ reading this book", "is Mary reading this book"],
  ["other", "Mary has _ been examined by John", "has Mary been examined by John"],
  ["SV", "Mary can _ leave", "can Mary leave"],
  ["SV", "Mary will _ have left", "will Mary have left"],
];
for (const adv of ["never", "rarely", "seldom", "hardly ever"]) {
  for (const [pattern, ordinary, inverted] of frequencyChains) {
    const first = L.capitalize(adv);
    const mid = unique(ordinary.replace("_", adv) + ".", pattern);
    const front = unique(first + " " + inverted + ".", pattern);
    assert.deepEqual(mid[1], front[1]);
    assert.deepEqual(mid[2].at(-2), front[2].at(-2));
    const a = view(mid), b = view(front);
    assert.ok(labelsOf(a).some(([l, w]) => l === "頻度の副詞" && w === adv));
    assert.ok(b.name.startsWith("倒置した平叙文"));
    assert.deepEqual(b.children.slice(0, 3).map((n) => n.word), [first, inverted.split(" ")[0], "Mary"]);
    assert.deepEqual(b.children.at(-1).modal, a.children.at(-1).modal);
  }
}
console.log(`Checked 4 negative adverbials with ${frequencyChains.length} chains in both orders.`);
checkTree("Mary need never leave.", "SV", [["法助動詞", "need"], ["頻度の副詞", "never"]]);
checkTree("Never need Mary leave.", "SV", [["前置した法助動詞", "need"]]);
checkTree("Mary dare never leave.", "SV", [["法助動詞", "dare"], ["頻度の副詞", "never"]]);
checkTree("Never dare Mary leave.", "SV", [["前置した法助動詞", "dare"]]);
checkTree("Never have I seen such a thing.", "SVO", [
  ["否定の副詞句", "Never"], ["前置した定形動詞", "have"], ["動詞 V", "seen"],
]);
checkTree("Never did John see Mary.", "SVO", [["倒置の do", "did"], ["動詞 V", "see"]]);
checkTree("John does read this book.", "SVO", [["強調の do", "does"], ["動詞 V", "read"]]);
checkTree("It was Mary who saw John.", "SVC", [
  ["分裂文の it", "It"], ["焦点 C・後続節の主語", "Mary"], ["分裂文の標識", "who"], ["主語 S の対応先", "← Mary"],
]);
checkTree("It was John whom Mary saw.", "SVC", [
  ["焦点 C・後続節の目的語", "John"], ["分裂文の標識", "whom"], ["目的語 O の空所", "← John"],
]);
checkTree("It was John Mary saw.", "SVC", [["分裂文の標識", "∅"], ["目的語 O の空所", "← John"]]);
checkTree("It was John that Mary said she saw.", "SVC", [["目的語 O の空所", "← John"]]);
checkTree("It was Mary that John talked to.", "SVC", [["前置詞の目的語 の空所", "← Mary"]]);
checkTree("It is I who am happy.", "SVC", [["主語 S の対応先", "← I"], ["動詞 V・be", "am"]]);
checkTree("It is me who is happy.", "SVC", [["主語 S の対応先", "← me"]]);
{
  const sentence = "It was the book that Mary read.";
  const [tag, choices] = P.parse(sentence);
  assert.equal(tag, "analyses");
  assert.deepEqual(choices.map((a) => view(a).name), ["平叙文・SVC", "分裂文・SVC"]);
  assert.deepEqual(choices.map(P.reproduce), [sentence, sentence]);
  assert.ok(labelsOf(view(choices[0])).some(([label]) => label.includes("関係節")));
  assert.ok(labelsOf(view(choices[1])).some(([label, w]) => label === "目的語 O の空所" && w === "← the book"));
}

checkTree("Doesn't he read this book?", "SVO", [
  ["前置した定形動詞", "Does"],
  ["主語 S・人称代名詞", "he"],
  ["助動詞・否定", "not"],
]);
checkTree("Should Mary leave?", "SV", [["前置した法助動詞", "Should"], ["動詞 V", "leave"]]);
checkTree("Does Mary have to leave?", "SV", [
  ["前置した定形動詞", "Does"], ["準助動詞・一般動詞", "have"], ["主語を共有する不定詞節", "to"],
]);
checkTree("Ought Mary not to leave?", "SV", [
  ["前置した法助動詞", "Ought"], ["否定", "not"], ["不定詞の標識", "to"],
]);
checkTree("Mary should have left.", "SV", [
  ["法助動詞", "should"], ["完了の助動詞", "have"], ["動詞 V", "left"],
]);
checkTree("Mary will be able to read the book.", "SVO", [
  ["法助動詞", "will"], ["助動詞・be", "be"], ["形容詞・能力", "able"], ["目的語 O・名詞句", "the book"],
]);
checkTree("Mary dares examine herself.", "SVO", [
  ["一般動詞・dare", "dares"], ["原形不定詞", ""], ["再帰目的語 O", "herself ← Mary"],
]);
checkTree("Which book does Mary have to read?", "SVO", [["目的語 O の空所", "← which book"]]);

const consequentUses = (tree) => tree.children.find((n) => n.name.startsWith("帰結節"))
  .children.at(-1).modal.readings.map((r) => r.use);
for (const [s, kind] of [
  ["If Mary leaves, John leaves.", "open-present"],
  ["If it rains, Mary will leave.", "open-future"],
  ["If Mary left, John left.", "open-past"],
  ["If John will leave, Mary will leave.", "other-condition"],
]) assert.deepEqual(view(unique(s, "SV")).conditions, [{ kind }], s);
const habit = view(unique("If Mary left, John would leave.", "SV"));
assert.deepEqual(habit.conditions, [
  { kind: "imagined", condition: "nonpast", consequence: "nonpast" }, { kind: "past-habit" },
]);
assert.deepEqual(consequentUses(habit), ["conditional-result", "habitual"]);
assert.equal(view(unique("When Mary left, John would leave.", "SV")).conditions, undefined);

const negativePast = view(unique("If Mary hadn't left, John wouldn't have left.", "SV"));
assert.equal(negativePast.children[1].word, "過去完了形・否定");
assert.deepEqual(negativePast.conditions, [{ kind: "imagined", condition: "earlier", consequence: "earlier" }]);
for (const [words, scope] of [["couldn't", "negates-modal"], ["might not", "negates-event"]]) {
  const tree = view(unique(`If Mary were tired, John ${words} leave.`, "SV"));
  assert.deepEqual(tree.children.at(-1).children.at(-1).modal.readings,
    [{ use: "conditional-possibility", time: "open-time", negation: scope }]);
}

let checkedConditions = 0;
for (const [condition, premise] of [["nonpast", "Mary were tired"], ["earlier", "Mary had left"]]) {
  for (const [consequence, vp] of [["nonpast", "leave"], ["earlier", "have left"]]) {
    for (const modal of ["would", "could", "might", "should"]) {
      const result = `John ${modal} ${vp}`;
      for (const s of [`If ${premise}, ${result}.`, `${result} if ${premise}.`]) {
        const tree = view(unique(s, "SV"));
        assert.deepEqual(tree.conditions, [{ kind: "imagined", condition, consequence }], s);
        assert.deepEqual(consequentUses(tree),
          [["could", "might"].includes(modal) ? "conditional-possibility" : "conditional-result"], s);
        assert.equal(tree.children[0].name, s.startsWith("If") ? "接続詞" : "帰結節・SV");
        checkedConditions++;
      }
    }
  }
}
console.log(`Checked ${checkedConditions} conditional forms in both clause orders.`);

const modalOf = (s) => view(unique(s, "SV")).children.at(-1).modal;
assert.deepEqual(modalOf("Mary should have left."), { word: "should", readings: [
  { use: "retrospective", time: "prior-completion", negation: "unnegated" },
  { use: "expectation", time: "prior-completion", negation: "unnegated" },
] });
assert.deepEqual(modalOf("Mary need not leave.").readings, modalOf("Mary does not have to leave.").readings);
assert.equal(modalOf("Mary must not leave.").readings[0].negation, "negates-event");
assert.equal(modalOf("Mary need not leave.").readings[0].negation, "negates-modal");
assert.deepEqual(modalOf("Mary may not leave.").readings.map((r) => r.negation), ["negates-event", "negates-modal"]);
assert.deepEqual(modalOf("Could Mary leave?").readings.map((r) => r.time), ["past-time", "open-time", "open-time"]);
assert.equal(modalOf("Mary was able to leave.").readings[0].time, "past-time");

checkTree("Reading books is fun.", "SVC", [
  ["主語 S・動名詞節", ""],
  ["動詞 V", "Reading"],
  ["目的語 O・名詞句", "books"],
  ["主格補語 C・形容詞", "fun"],
]);
checkTree("Is reading books fun?", "SVC", [["動詞 V", "reading"]]);
checkTree("My hobby is reading books.", "SVC", [
  ["所有格", "My"],
  ["主格補語 C・動名詞節", ""],
  ["意味上の主語", "I"],
]);
checkTree("John is reading books.", "SVO", [["助動詞・否定", "is"], ["動詞 V", "reading"]]);
checkTree("Having been examined by Mary is important.", "SVC", [
  ["助動詞・be", "Having been"],
  ["受動・過去分詞", "examined"],
]);
checkTree("John does not mind him reading books.", "SVO", [
  ["目的語 O・動名詞節", ""],
  ["意味上の主語・目的格", "him"],
]);
checkTree("John's examining himself is important.", "SVC", [
  ["意味上の主語・所有格", "John's"],
  ["再帰目的語 O", "himself ← John"],
]);
const [herTag, herAnalyses] = P.parse("Her reading books is fun.");
assert.equal(herTag, "analyses");
assert.deepEqual(
  herAnalyses.map((a) => labelsOf(view(a)).find(([, word]) => word === "Her")[0]),
  ["意味上の主語・所有格", "意味上の主語・目的格"],
);

checkTree("She came home a famous singer.", "SV", [
  ["動詞 V", "came"],
  ["方向を表す副詞", "home"],
  ["二次述語・名詞句", "a famous singer"],
  ["冠詞", "a"],
  ["形容詞", "famous"],
  ["名詞・単数", "singer"],
  ["意味上の主語", "she"],
]);
checkTree("They came home famous singers.", "SV", [
  ["二次述語・名詞句", "famous singers"],
  ["名詞・複数", "singers"],
]);
checkTree("Tom came home hungry.", "SV", [
  ["二次述語・形容詞", "hungry"], ["意味上の主語", "Tom"],
]);
checkTree("Tom left his office tired.", "SVO", [
  ["動詞 V", "left"],
  ["目的語 O・名詞句", "his office"],
  ["所有格", "his"],
  ["二次述語・形容詞", "tired"],
  ["意味上の主語", "Tom"],
]);
checkTree("Which office did Tom leave tired?", "SVO", [
  ["目的語 O の空所", "← which office"],
  ["意味上の主語", "Tom"],
]);
checkTree("Tom made Mary tired.", "SVOC", [["目的格補語 C・形容詞", "tired"]]);
checkTree("Mary went home happy.", "SV", [["意味上の主語", "Mary"]]);
checkTree("John left the hospital tired.", "SVO", [["意味上の主語", "John"]]);

// The matrix predicate selects the shape of C. A passive matrix
// changes bare to to-infinitive, while the -ing form remains intact.
checkTree("They make Mary see it.", "SVOC", [
  ["動詞 V・使役", "make"],
  ["目的語 O", "Mary"],
  ["目的格補語 C・原形不定詞", ""],
  ["意味上の主語", "Mary"],
  ["動詞 V", "see"],
  ["目的語 O・人称代名詞", "it"],
]);
checkTree("I saw him crossing the street.", "SVOC", [
  ["動詞 V・知覚", "saw"],
  ["目的格補語 C・現在分詞", ""],
  ["意味上の主語", "him"],
  ["動詞 V", "crossing"],
  ["目的語 O・名詞句", "the street"],
]);
checkTree("I had it fixed by John.", "SVOC", [
  ["目的格補語 C・過去分詞", ""],
  ["受動・過去分詞", "fixed"],
  ["前置詞の目的語", "John"],
]);
checkTree("Which book did they make Mary read?", "SVOC", [
  ["意味上の主語", "Mary"],
  ["目的語 O の空所", "← which book"],
]);
checkTree("Mary finds the book easy to read.", "SVOC", [
  ["動詞 V・判断", "finds"],
  ["目的格補語 C・Tough 構文", "easy"],
  ["目的語 O の空所", "← the book"],
]);
checkTree("Mary saw the book as easy.", "SVOC", [
  ["動詞 V・判断", "saw"],
  ["判断の標識", "as"],
  ["目的格補語 C・形容詞", "easy"],
]);
checkTree("I believe him to be a teacher.", "SVOC", [
  ["繰り上げ目的語 O・人称代名詞", "him"],
  ["目的格補語 C・ECM", "to"],
  ["意味上の主語", "him"],
]);
checkTree("I believe that he is a teacher.", "SVO", [
  ["接続詞", "that"],
  ["主語 S・人称代名詞", "he"],
]);
for (const [sentence, label, word] of [
  ["Mary was made to see it.", "受動の補語・to 不定詞", "to"],
  ["He was seen crossing the street.", "受動の補語・現在分詞", ""],
  ["She was heard to sing.", "受動・知覚", "heard"],
  ["He is believed to have read the book.", "完了の助動詞", "have"],
  ["He is believed by Mary to have read the book.", "前置詞の目的語", "Mary"],
  ["Which book is he believed to have read?", "目的語 O の空所", "← which book"],
  ["There is believed to be a problem.", "主語 S（形式主語）", "There"],
]) {
  const labels = labelsOf(view(unique(sentence, "other")));
  assert.ok(labels.some(([l, w]) => l === label && w === word), sentence);
}
for (const sentence of ["I saw the boy reading a book.", "I had the chair fixed."]) {
  const [tag, readings] = P.parse(sentence);
  assert.equal(tag, "analyses");
  assert.deepEqual(readings.map(mainPattern), ["SVOC", "SVO"]);
  assert.match(JSON.stringify(view(readings[0])), /目的格補語 C/);
  assert.match(JSON.stringify(view(readings[1])), /後置修飾/);
  for (const reading of readings) assert.equal(P.reproduce(reading), sentence);
}

// Cross lexical frames with the same lower verb. Do not accidentally
// license the passive of let/have or a participle complement of make.
const selections = [
  ["sees", "seen", true, true],
  ["hears", "heard", true, true],
  ["makes", "made", false, true],
  ["lets", "let", false, false],
  ["has", "had", true, false],
];
for (const [finite, pastPart, parts, passive] of selections) {
  for (const [sentence, allowed] of [
    [`Mary ${finite} him sing.`, true],
    [`Mary ${finite} him singing.`, parts],
    [`Mary ${finite} him examined.`, parts],
    [`Mary ${finite} him to sing.`, false],
    [`Mary ${finite} he sing.`, false],
    [`He was ${pastPart} to sing.`, passive],
    [`He was ${pastPart} singing.`, passive && parts],
    [`He was ${pastPart} sing.`, false],
  ]) {
    if (allowed) unique(sentence, sentence.startsWith("He ") ? "other" : "SVOC");
    else assert.equal(P.parse(sentence)[0], "rejected", sentence);
  }
}
console.log(`Checked ${selections.length} event verbs in 8 frames.`);

// Test simple and perfect, active and passive in each environment.
const ingForms = ["reading books", "having read books", "being examined", "having been examined"];
for (const phrase of ingForms) {
  const initial = L.capitalize(phrase);
  unique(initial + " is important.", "SVC");
  unique("My hobby is " + phrase + ".", "SVC");
  unique("Mary enjoys " + phrase + ".", "SVO");
  unique("John does not mind his " + phrase + ".", "SVO");
  unique("John does not mind him " + phrase + ".", "SVO");
  unique("The boy " + phrase + " is John.", "SVC");
}
console.log(`Checked ${ingForms.length} -ing forms in 6 positions.`);

checkTree("This is a book.", "SVC", [
  ["主語 S・指示代名詞・単数", "This"],
  ["動詞 V・be", "is"],
  ["主格補語 C・名詞句", "a book"],
  ["冠詞", "a"],
  ["名詞・単数", "book"],
]);
checkTree("These books are old.", "SVC", [
  ["限定詞", "These"],
  ["名詞・複数", "books"],
  ["主格補語 C・形容詞", "old"],
]);
checkTree("John is easy to persuade.", "SVC", [
  ["主格補語 C・Tough 構文", "easy"],
  ["意味上の主語", "一般の人"],
  ["動詞 V", "persuade"],
  ["目的語 O の空所", "← John"],
]);
checkTree("John is difficult for Mary to see.", "SVC", [
  ["主格補語 C・Tough 構文", "difficult"],
  ["不定詞節", "for"],
  ["意味上の主語", "Mary"],
  ["不定詞の標識", "to"],
  ["動詞 V", "see"],
  ["目的語 O の空所", "← John"],
]);
checkTree("This book is too difficult for her to read.", "SVC", [
  ["主格補語 C・程度構文", "too difficult"],
  ["意味上の主語・人称代名詞", "her"],
  ["目的語 O の空所", "← this book"],
]);
checkTree("John is old enough to read this book.", "SVC", [
  ["主格補語 C・程度構文", "old enough"], ["程度副詞・形容詞の後", "enough"],
  ["意味上の主語", "John"], ["目的語 O・名詞句", "this book"],
]);
checkTree("The book is easy enough for Mary to read.", "SVC", [
  ["意味上の主語", "Mary"], ["目的語 O の空所", "← the book"],
]);
checkReading("John has enough books to read.", 1, "SVO", [
  ["数量を表す限定詞", "enough"], ["名詞・複数", "books"],
  ["意味上の主語", "John"], ["目的語 O の空所", "← enough books"],
]);
// Adding a sense should place it in every appropriate construction.
// Check the trees, since a spelling such as fast also has an adverb use.
for (const a of Adjectives.adjectives) {
  const base = M["adjective-form"](a), comparative = M["comparative-form"](a);
  const [state] = Adjectives["state-use"](a);
  const [units, extent] = Adjectives.measurement(a);
  function countReadings(sentence, matches, expected) {
    const [tag, result] = P.parse(sentence);
    assert.notEqual(tag, "unknown-word", sentence);
    const trees = tag === "analyses" ? result.filter(([, s]) => matches(s)) : [];
    assert.equal(trees.length, expected ? 1 : 0, sentence);
    for (const entry of trees) assert.equal(P.reproduce(entry), sentence);
  }
  countReadings(`Tom is ${base}.`, (s) => s[3][0] === "copular", true);
  for (const head of ["Tom becomes", "Tom looks"])
    countReadings(`${head} ${base}.`, (s) => s[3][0] === "link-adjective", true);
  countReadings(`The ${base} boy is Tom.`, (s) => s[2][4][0] === "modified", true);
  for (const head of ["Tom came home", "Tom left his office"])
    countReadings(`${head} ${base}.`, (s) => s[3][0] === "depictive", state === "permitted");
  for (const [quantity, axis] of [["two years", "age-units"], ["two meters", "length-units"]]) {
    countReadings(`Tom is ${quantity} ${base}.`, (s) => s[3][0] === "extent",
      units === axis && extent[0] === "absolute-and-difference");
    countReadings(`Tom is ${quantity} ${comparative}.`, (s) => s[3][0] === "difference", units === axis);
  }
}
checkTree("Tom came home fast.", "SV", [["様態副詞", "fast"]]);
console.log(`Checked ${Adjectives.adjectives.length} adjective entries in 10 positions.`);

// Compare all three grades independently of the word forms in Agda.
// Each superlative NP also checks internal plural vs external singular.
const adjectiveGrades = [
  ["wide", "wider", "widest"],
  ["old", "older", "oldest"], ["young", "younger", "youngest"],
  ["good", "better", "best"], ["bad", "worse", "worst"],
  ["happy", "happier", "happiest"], ["easy", "easier", "easiest"],
  ["hungry", "hungrier", "hungriest"], ["late", "later", "latest"],
  ["big", "bigger", "biggest"], ["tall", "taller", "tallest"],
  ["red", "redder", "reddest"], ["small", "smaller", "smallest"],
  ["fast", "faster", "fastest"], ["famous", "more famous", "most famous"],
  ["careful", "more careful", "most careful"], ["tired", "more tired", "most tired"],
  ["beautiful", "more beautiful", "most beautiful"],
  ["difficult", "more difficult", "most difficult"], ["valuable", "more valuable", "most valuable"],
];
for (const [base, comparative, superlative] of adjectiveGrades) {
  checkTree(`John is not as ${base} as Mary.`, "SVC", [["原級", base], ["比較対象", "Mary"]]);
  checkTree(`John is ${comparative} than she is.`, "SVC", [
    ["比較級", comparative], ["比較節に残る be", "is"], ["形容詞", base],
  ]);
  checkTree(`John is the ${superlative} boy in this class.`, "SVC", [
    ["最上級", superlative], ["比較範囲", "in this class"],
  ]);
  checkTree(`One of the ${superlative} books is red.`, "SVC", [
    ["集合の中の一つ", "One of the"], ["名詞・複数", "books"], ["動詞 V・be", "is"],
  ]);
  checkTree(`The ${superlative} books are red.`, "SVC", [["名詞・複数", "books"], ["動詞 V・be", "are"]]);
}
console.log(`Checked ${adjectiveGrades.length} adjectives in 5 comparison frames.`);
checkTree("John is the oldest of the three.", "SVC", [["比較範囲", "of the three"]]);
checkTree("John is much older than Mary.", "SVC", [["比較級の強調", "much"]]);
checkTree("John is two years older than Mary.", "SVC", [["差を表す数量", "two years"], ["比較級", "older"]]);
checkTree("John is twice as old as Mary.", "SVC", [["倍率", "twice"], ["原級", "old"]]);
checkTree("This book is more and more difficult.", "SVC", [["比較級の反復", "more and more difficult"]]);
checkTree("John runs fastest.", "SV", [["副詞の最上級", "fastest"]]);
checkTree("Mary sings better than John.", "SV", [["比較級", "better"]]);
checkTree("John runs as fast as Mary.", "SV", [["原級", "fast"]]);
checkTree("John reads this book more carefully than Mary does.", "SVO", [
  ["副詞の比較", "more carefully"], ["比較節に残る助動詞", "does"], ["様態副詞", "carefully"],
]);
for (const [subject, aux] of [["Mary", "does"], ["they", "do"], ["she", "did"]]) {
  for (const [q, marker] of [["more", "than"], ["fewer", "than"], ["as many", "as"]]) {
    checkTree(`John reads ${q} books ${marker} ${subject} ${aux}.`, "SVO", [
      ["数量の比較", q], ["比較節", marker], ["比較節に残る助動詞", aux],
      ["復元した動詞", "read"], ["数量を比べる名詞句", "books"],
    ]);
  }
  for (const [q, marker] of [["more", "than"], ["less", "than"], ["as much", "as"]]) {
    checkTree(`John has ${q} water ${marker} ${subject} ${aux}.`, "SVO", [
      ["数量の比較", q], ["比較節", marker], ["比較節に残る助動詞", aux],
      ["復元した動詞", "have"], ["不可算名詞", "water"],
    ]);
  }
}
{
  const s = "The more I read, the more I learn.";
  const [tag, choices] = P.parse(s);
  assert.equal(tag, "analyses");
  assert.deepEqual(choices.map((a) => view(a).children[0].word), ["現在", "現在", "過去", "過去"]);
  for (const [index, a] of choices.entries()) {
    assert.equal(P.reproduce(a), s);
    const tree = view(a);
    assert.equal(tree.name, "相関比較");
    const object = index % 2 === 1;
    assert.equal(tree.children[0].children[1].name, object ? "数量・目的語" : "程度");
    assert.equal(labelsOf(tree.children[0]).some(([l, w]) => l === "目的語 O の空所" && w === "← more"), object);
    assert.equal(tree.children[1].word, "現在");
  }
}
for (const phrase of ["one of the oldest books", "the best boy in this class", "less water", "more old books"]) {
  assert.deepEqual(viewer.phrases(phrase).map((x) => x.text), [phrase]);
}

checkTree("John is no taller than Mary.", "SVC", [
  ["比較を修飾する no", "no"], ["比較対象", "Mary"],
]);
checkTree("Mary is no less a scientist than John.", "SVC", [
  ["比較を修飾する no", "no"], ["比較の基準", "than"], ["比較対象", "John"],
]);

// Check the order of the leaves, including the position of the article.
const phraseCases = [
  ["such an old book", ["前位限定詞・such", "冠詞", "形容詞", "名詞・単数"]],
  ["such good news", ["前位限定詞・such", "形容詞", "不可算名詞"]],
  ["so old a book", ["程度副詞・冠詞の前", "形容詞", "冠詞", "名詞・単数"]],
  ["too good an apple", ["程度副詞・冠詞の前", "形容詞", "冠詞", "名詞・単数"]],
  ["both the books", ["前位限定詞", "冠詞", "名詞・複数"]],
  ["half the water", ["前位限定詞", "冠詞", "不可算名詞"]],
  ["no such book", ["否定の限定詞", "種類を表す such", "名詞・単数"]],
  ["what a good book", ["感嘆の what", "冠詞", "形容詞", "名詞・単数"]],
  ["what good news", ["感嘆の what", "形容詞", "不可算名詞"]],
  ["how difficult a problem", ["程度副詞・冠詞の前", "形容詞", "冠詞", "名詞・単数"]],
  ["however difficult a problem", ["程度副詞・冠詞の前", "形容詞", "冠詞", "名詞・単数"]],
];
for (const [input, labels] of phraseCases) {
  const results = viewer.phrases(input);
  assert.equal(results.length, 1, input);
  assert.equal(results[0].text, input);
  const { children } = results[0].tree;
  assert.deepEqual(children.map((n) => n.name), labels, input);
  assert.equal(children.map((n) => n.word).join(" "), input);
}
for (const input of ["so a good book", "such good book", "such a good news", "both the book",
  "enough book", "what an good book", "however a difficult problem", "how difficult problems",
  "as good a book", "no such a book", "no less a scientist as John"])
  assert.deepEqual(viewer.phrases(input), [], input);
assert.equal(viewer.phrases("so old a book")[0].tree.name, "名詞句");
assert.equal(viewer.phrases("the deer").length, 2);
assert.deepEqual(P["parse-np"]("what a good book"), []);
assert.deepEqual(P["parse-front-degree"]("such a good book"), []);
checkTree("This is as good a book as that one.", "SVC", [
  ["比較の基準", "as"], ["比較対象・代用表現", "that one"],
]);

checkTree("Which book does John know that Mary read?", "SVO", [
  ["疑問句・目的語", "Which book"],
  ["接続詞", "that"],
  ["目的語 O の空所", "← which book"],
]);
checkTree("Which book does John know Mary read?", "SVO", [
  ["接続詞省略", "∅ (that)"],
  ["目的語 O の空所", "← which book"],
]);
checkTree("The student who reads this book is happy.", "SVC", [["関係詞・主語", "who"]]);
checkTree("The book which Mary read is old.", "SVC", [["関係詞・目的語", "which"]]);
checkTree("The book Mary read is old.", "SVC", [
  ["関係詞省略・目的語", "∅"],
  ["目的語 O の空所", "← The book"],
]);
checkTree("They gave Mary a book.", "SVOO", [
  ["間接目的語 O₁", "Mary"],
  ["直接目的語 O₂・名詞句", "a book"],
]);
checkTree("They made Mary a teacher.", "SVOC", [
  ["目的語 O", "Mary"],
  ["目的格補語 C・名詞句", "a teacher"],
]);

checkTree("It is raining.", "SV", [["主語 S（天候の it）", "It"]]);
checkReading("It is difficult for Mary to read.", 1, "SVC", [
  ["形式主語 S（外置）", "It"], ["真主語・不定詞節", "for"], ["動詞 V", "read"],
]);
checkReading("It is difficult for Mary to read.", 0, "SVC", [
  ["主語 S・人称代名詞", "It"], ["目的語 O の空所", "← it"],
]);
checkTree("The book is difficult for Mary to read.", "SVC", [
  ["主格補語 C・Tough 構文", "difficult"], ["目的語 O の空所", "← the book"],
]);
checkTree("It is difficult for Mary to read the book.", "SVC", [
  ["形式主語 S（外置）", "It"], ["真主語・不定詞節", "for"],
  ["意味上の主語", "Mary"], ["目的語 O・名詞句", "the book"],
]);
checkTree("It is difficult to believe that Mary reads the book.", "SVC", [
  ["真主語・不定詞節", "to"], ["動詞 V", "believe"], ["目的語 O・平叙の補文・SVO", "現在"],
]);
checkTree("It is clear that Mary reads the book.", "SVC", [
  ["真主語・定形節・SVO", "現在"], ["接続詞", "that"],
]);
checkTree("Which book is it clear that Mary read?", "SVC", [
  ["真主語・定形節・SVO", "過去"], ["目的語 O の空所", "← which book"],
]);
checkTree("I find it easy to examine myself.", "SVOC", [
  ["形式目的語 O（外置）", "it"], ["真目的語・不定詞節", "to"], ["再帰目的語 O", "myself ← I"],
]);
checkTree("Mary makes it possible to read the book.", "SVOC", [
  ["真目的語・不定詞節", "to"], ["意味上の主語", "一般の人"],
]);
checkTree("Mary made it clear that John left.", "SVOC", [
  ["形式目的語 O（外置）", "it"], ["真目的語・定形節・SV", "過去"],
]);

const leaving = "I found it difficult to leave.";
const [leavingTag, readings] = P.parse(leaving);
assert.equal(leavingTag, "analyses");
assert.equal(readings.length, 2);
for (const r of readings) assert.equal(P.reproduce(r), leaving);
assert.ok(labelsOf(view(readings[0])).some(([label]) => label === "真目的語・不定詞節"));
assert.ok(labelsOf(view(readings[1])).some(([label, word]) => label === "目的語 O の空所" && word === "← it"));

checkTree("To live is to learn.", "SVC", [
  ["主語 S・名詞的用法", "To"],
  ["主格補語 C・名詞的用法", "to"],
]);
checkReading("I have a book to read.", 0, "SVO", [
  ["形容詞的用法・名詞が主語", "to"], ["意味上の主語", "a book"],
]);
checkReading("I have a book to read.", 1, "SVO", [
  ["形容詞的用法・名詞が目的語", "to"],
  ["意味上の主語", "I"],
  ["目的語 O の空所", "← a book"],
]);
checkTree("I have a book for him to read.", "SVO", [
  ["意味上の主語・人称代名詞", "him"],
  ["目的語 O の空所", "← a book"],
]);
checkTree("I have a book to be read by John.", "SVO", [
  ["形容詞的用法・名詞が主語", "to"],
  ["意味上の主語", "a book"],
  ["受動・過去分詞", "read"],
  ["前置詞の目的語", "John"],
]);
checkTree("Who did John come to see?", "SV", [
  ["副詞的用法・目的", "to"],
  ["意味上の主語", "John"],
  ["目的語 O の空所", "← who"],
]);

checkTree("The sleeping boy is John.", "SVC", [
  ["現在分詞・前置修飾", "sleeping"],
  ["名詞・単数", "boy"],
]);
checkTree("The fallen tree is old.", "SVC", [["過去分詞・前置修飾（自動詞）", "fallen"]]);
checkTree("A broken chair is old.", "SVC", [["過去分詞・前置修飾（受動）", "broken"]]);
checkTree("The boy reading a book is John.", "SVC", [
  ["現在分詞・後置修飾（能動）", ""],
  ["意味上の主語", "The boy"],
  ["動詞 V", "reading"],
  ["目的語 O・名詞句", "a book"],
  ["動詞 V・be", "is"],
  ["主格補語 C", "John"],
]);
checkTree("The boy is reading a book.", "SVO", [
  ["助動詞・否定", "is"],
  ["動詞 V", "reading"],
]);
checkTree("The book written by Mary is old.", "SVC", [
  ["過去分詞・後置修飾（受動）", ""],
  ["意味上の主語", "The book"],
  ["受動・過去分詞", "written"],
  ["動作主", "by"],
  ["前置詞の目的語", "Mary"],
]);
checkTree("The chairs being fixed by John are old.", "SVC", [
  ["現在分詞・後置修飾（受動）", ""],
  ["助動詞・be", "being"],
  ["受動・過去分詞", "fixed"],
]);
checkTree("The students having been examined by Mary left.", "SV", [
  ["完了分詞・後置修飾（受動）", ""],
  ["助動詞・be", "having been"],
  ["受動・過去分詞", "examined"],
]);

checkTree("Having read this book, Mary left.", "SV", [
  ["分詞構文・完了分詞（能動）", ""],
  ["意味上の主語", "Mary"],
  ["完了の助動詞", "Having"],
  ["目的語 O・名詞句", "this book"],
  ["主節・SV", "過去"],
]);
checkTree("Weather permitting, we'll go.", "SV", [
  ["独立分詞構文・現在分詞（能動）", ""],
  ["分詞節の主語・名詞句", "Weather"],
  ["動詞 V", "permitting"],
  ["主語 S・人称代名詞", "we"],
  ["動詞 V", "go"],
]);
checkTree("Not having been examined by John, Mary left.", "SV", [
  ["分詞構文・完了分詞（受動）", ""],
  ["分詞節の否定", "Not"],
  ["助動詞・be", "having been"],
  ["受動・過去分詞", "examined"],
]);
checkTree("Examined by John, Mary left.", "SV", [
  ["分詞構文・過去分詞（受動）", ""],
  ["受動・過去分詞", "Examined"],
]);
checkTree("Mary left, John examining himself.", "SV", [
  ["分詞節の主語", "John"],
  ["再帰目的語 O", "himself ← John"],
]);
checkTree("There being a problem, Mary left.", "SV", [
  ["分詞節の主語（形式主語）", "There"],
  ["存在するもの", "a problem"],
]);
checkTree("Time permitting, Mary reads this book.", "SVO", [
  ["分詞節の主語・名詞句", "Time"],
  ["主節・SVO", "現在"],
]);

// Vary the subject, polarity and position independently of voice and aspect.
const participles = ["examining Mary", "having examined Mary", "examined by Mary",
  "being examined by Mary", "having been examined by Mary"];
for (const part of participles) {
  for (const actor of ["", "John "]) {
    for (const neg of ["", "not "]) {
      const words = actor + neg + part;
      const before = unique(L.capitalize(words) + ", Tom left.", "SV");
      const after = unique("Tom left, " + words + ".", "SV");
      assert.deepEqual(before[1], after[1], words);
      for (const [a, index] of [[before, 0], [after, 1]]) {
        const branches = view(a).children;
        assert.equal(branches[1 - index].name, "主節・SV");
        const clause = branches[index];
        assert.ok(clause.name.startsWith(actor ? "独立分詞構文" : "分詞構文"));
        assert.equal(clause.children[0].word, actor ? "John" : "Tom");
        assert.equal(clause.children[0].kind, actor ? "noun" : "implicit");
        assert.equal(clause.children[1].name === "分詞節の否定", Boolean(neg));
      }
    }
  }
}
console.log(`Checked ${participles.length} participle forms with 2 subjects, 2 polarities and 2 positions.`);

// Check form selection independently of how plausible an aspect is
// in a given context, including the rare perfect progressive passive.
const sites = [
  ["SVC", (v) => "To " + v + " is important."],
  ["SVC", (v) => "For her to " + v + " is important."],
  ["SVC", (v) => "It is important to " + v + "."],
  ["SVC", (v) => "It is important for her to " + v + "."],
  ["SVOC", (v) => "Mary finds it important to " + v + "."],
  ["SVC", (v) => "The goal is to " + v + "."],
  ["SVO", (v) => "John wants to " + v + "."],
  ["SV", (v) => "John came to " + v + "."],
  ["SV", (v) => "John left so as to " + v + "."],
  ["SV", (v) => "In order not to " + v + ", John left."],
  ["SVO", (v) => "I have a teacher to " + v + "."],
];
const infinitives = [
  "examine Mary",
  "be examining Mary",
  "have examined Mary",
  "have been examining Mary",
  "be examined by Mary",
  "be being examined by Mary",
  "have been examined by Mary",
  "have been being examined by Mary",
];
for (const [pattern, frame] of sites) {
  for (const infinitive of infinitives) {
    const sentence = frame(infinitive);
    const tree = view(unique(sentence, pattern));
    assert.doesNotMatch(JSON.stringify(tree), /undefined/, sentence);
  }
}
console.log(`Checked ${infinitives.length} infinitive forms in ${sites.length} positions.`);

// Check the entire auxiliary chain after each new finite modal,
// including the marker after ought and the licensing of need / dare.
const addedModals = ["must", "shall", "should", "ought", "need", "dare"];
for (const modal of addedModals) {
  for (const v of infinitives) {
    const tail = (modal === "ought" ? "to " : "") + v;
    const pattern = v.endsWith("by Mary") ? "other" : "SVO";
    const statement = "John " + modal + " " + tail + ".";
    if (["need", "dare"].includes(modal)) assert.equal(P.parse(statement)[0], "rejected", statement);
    else unique(statement, pattern);
    unique("John " + modal + " not " + tail + ".", pattern);
    unique(L.capitalize(modal) + " John " + tail + "?", pattern);
    unique(L.capitalize(modal) + " John not " + tail + "?", pattern);
  }
}
console.log(`Checked ${addedModals.length} modals with ${infinitives.length} chains in 4 environments.`);

// Cross NP shapes with argument positions, irrespective of Literal.
// Each row supplies the nominative, accusative, and finite agreement.
const forms = [
  ["John", "John", "is"],
  ["she", "her", "is"],
  ["this", "this", "is"],
  ["that", "that", "is"],
  ["these", "these", "are"],
  ["those", "those", "are"],
  ["that student", "that student", "is"],
  ["those students", "those students", "are"],
  ["a teacher", "a teacher", "is"],
  ["the old book", "the old book", "is"],
  ["books", "books", "are"],
  ["water", "water", "is"],
  ["the book that Mary read", "the book that Mary read", "is"],
  ["whoever wins", "whoever wins", "is"],
  ["whatever Mary recommends", "whatever Mary recommends", "is"],
  ["whichever books Mary chooses", "whichever books Mary chooses", "are"],
  ["a sleeping boy", "a sleeping boy", "is"],
  ["the boys reading a book", "the boys reading a book", "are"],
  ["the book written by Mary", "the book written by Mary", "is"],
  ["enough books", "enough books", "are"],
  ["enough water", "enough water", "is"],
  ["such an old book", "such an old book", "is"],
  ["such good news", "such good news", "is"],
  ["so old a book", "so old a book", "is"],
  ["as good a book as that one", "as good a book as that one", "is"],
  ["both the old books", "both the old books", "are"],
  ["half the book", "half the book", "is"],
  ["half the books", "half the books", "are"],
  ["all the books", "all the books", "are"],
  ["no such book", "no such book", "is"],
  ["John and Mary", "John and Mary", "are"],
  ["John and I", "John and me", "are"],
  ["he and she", "him and her", "are"],
  ["the boy and his brother", "the boy and his brother", "are"],
];
for (const [subject, object, be] of forms) {
  const s = subject[0].toUpperCase() + subject.slice(1);
  const demonstrative = be === "is" ? "This" : "These";
  const reference = unique(`${s} came.`, "SV")[1][2];
  const positions = [
    [`${s} ${be} old.`, "SVC", (tree) => tree[2]],
    [`Mary examined ${object}.`, "SVO", (tree) => tree[3][2]],
    [`John showed ${object} a book.`, "SVOO", (tree) => tree[3][2]],
    [`John showed Mary ${object}.`, "SVOO", (tree) => tree[3][3]],
    [`They made ${object} happy.`, "SVOC", (tree) => tree[3][2]],
    [`${demonstrative} ${be} ${object}.`, "SVC", (tree) => tree[3][1]],
    [`They call him ${object}.`, "SVOC", (tree) => tree[3][3]],
  ];
  for (const [sentence, pattern, pick] of positions) {
    assert.deepEqual(pick(unique(sentence, pattern)[1]), reference, sentence);
  }
}
console.log(`Checked ${forms.length} NP forms in 8 positions.`);

for (const [sentence, prefix, kind, tip] of [
  ["Me and John are here.", "", "conjunct-case", "主格"],
  ["John and me are here.", "John and", "conjunct-case", "主格"],
  ["Mary saw I and John.", "Mary saw", "conjunct-case", "目的格"],
  ["Mary saw John and I.", "Mary saw John and", "conjunct-case", "目的格"],
  ["Mary saw John and.", "Mary saw John and", "conjunct-np", "もう一つ"],
  ["John and Mary is here.", "John and Mary", "finite-verb", "なら are"],
  ["Does John and Mary sleep?", "Does John and Mary", "inverted-agreement", "三人称複数"],
  ["How many water did Mary drink?", "How many", "amount-head", "可算名詞の複数形"],
  ["How many old book did Mary read?", "How many old", "amount-head", "複数形"],
  ["How much books did Mary read?", "How much", "amount-head", "不可算名詞"],
  ["How many books Mary read?", "How many books", "amount-order", "助動詞"],
  ["How many boys is here?", "How many boys", "finite-verb", "なら are"],
  ["How much water are here?", "How much water", "finite-verb", "なら is"],
  ["How many books do Mary read?", "How many books do Mary", "inverted-agreement", "三人称単数"],
  ["How much water does they drink?", "How much water does they", "inverted-agreement", "三人称複数"],
  ["How many boys examines themselves?", "How many boys", "amount-order", "複数扱い"],
  ["I know how much water did Mary drink.", "I know how much water", "embedded-order", "間接疑問文"],
  ["How much water did Mary drank?", "How much water did Mary", "selected-verb", "原形"],
  ["How much water did Mary drink it?", "How much water did Mary drink it", "required-gap", "空所"],
  ["Whose did Mary read?", "Whose", "whose-head", "可算名詞"],
  ["Whom lives here?", "Whom", "whom-subject", "目的格"],
  ["I know whom did Mary see.", "I know whom", "embedded-order", "間接疑問文"],
  ["To who did Mary talk?", "To", "prep-question-np", "to whom"],
  ["To whom Mary talked?", "To whom", "pp-order", "直接疑問文"],
  ["To whom did Mary talk to?", "To whom did Mary talk", "repeated-prep", "前置詞"],
  ["On whom did Mary talk?", "On whom did Mary", "prep-selection", "on"],
  ["I know to whom did Mary talk.", "I know to whom", "embedded-order", "間接疑問文"],
  ["Where John lives?", "Where", "adverb-order", "直接疑問文"],
  ["Where do John live?", "Where do John", "adverb-agreement", "三人称単数"],
  ["Where does John lives?", "Where does John", "selected-verb", "原形"],
  ["I know where does John live.", "I know where", "embedded-order", "間接疑問文"],
  ["How far did John sleep?", "How far did John sleep", "adverb-conflict", "移動距離"],
  ["How long did John sleep three hours?", "How long did John sleep three hours", "adverb-conflict", "期間"],
  ["How long did Mary examine?", "How long did Mary examine", "required-object", "目的語"],
  ["Mary became.", "Mary became", "link-complement", "名詞句"],
  ["John tried not leave.", "John tried not", "negative-to", "not to"],
  ["To see Mary, John slept.", "To see Mary , John slept", "purpose-main", "目的句"],
  ["John left in order see Mary.", "John left in order", "purpose-link", "in order that"],
  ["John left so as Mary could see him.", "John left so as", "purpose-link", "so that"],
  ["John left in order not see Mary.", "John left in order not", "negative-to", "not to"],
  ["John left so that could sleep.", "John left so that", "finite-purpose-subject", "主語と動詞"],
  ["In order that could sleep, John left.", "In order that", "finite-purpose-subject", "主語と動詞"],
  ["Mary picked up it.", "Mary picked up", "particle-order", "up の間"],
  ["Mary turned off it.", "Mary turned off", "particle-order", "off の間"],
  ["They picked up her.", "They picked up", "particle-order", "人称代名詞"],
  ["Mary picked up herself.", "Mary picked up", "particle-order", "再帰代名詞"],
  ["Up which book did Mary pick?", "Up which book did Mary", "fronted-particle", "不変化詞"],
  ["On which computer did Mary turn?", "On which computer did Mary", "fronted-particle", "on"],
  ["The book up which Mary picked is old.", "The book up which Mary", "fronted-particle", "関係詞"],
  ["Mary turned it.", "Mary turned it", "particle-required", "不変化詞"],
  ["Mary looked it at.", "Mary looked", "prep-position", "at を目的語の前"],
  ["Mary looks John.", "Mary looks", "link-complement", "look at John"],
  ["Mary looks at he.", "Mary looks at", "required-object", "目的格"],
  ["Does Mary looks happy?", "Does Mary", "selected-verb", "原形"],
  ["Did Mary became a teacher?", "Did Mary", "selected-verb", "原形"],
  ["Tom arrived careful.", "Tom arrived", "excluded-state", "副詞"],
  ["Tom arrived famous.", "Tom arrived", "unassessed-state", "未判断"],
  ["John, Mary knows, lives here.", "John ,", "aside-marker", "省い"],
  ["John, that Mary knows, lives here.", "John ,", "aside-marker", "that"],
  ["John, who lives here is a teacher.", "John , who lives here", "relative-comma", "コンマ"],
  ["John, whom lives here, is a teacher.", "John , whom", "whom-subject", "目的格"],
  ["The house in that John lives is old.", "The house in", "pp-marker", "which"],
  ["John, my brother lives here.", "John , my brother", "apposition-comma", "コンマ"],
  ["The news Mary arrived is good.", "The news Mary arrived", "content-that", "that"],
  ["John slept one hours.", "John slept one", "measure-number", "単数"],
  ["John walked three mile.", "John walked three", "measure-number", "複数"],
  ["John slept three miles.", "John slept three", "measure-unit", "時間"],
  ["The book costs.", "The book costs", "price-required", "金額"],
  ["The book costs ten hours.", "The book costs ten", "measure-unit", "金額"],
  ["The river is ten meters.", "The river is ten meters", "measure-adjective", "wide"],
  ["John is two years taller than Mary.", "John is two years", "measure-adjective", "年齢"],
  ["Mary reads a book every days.", "Mary reads a book every", "every-interval", "単数"],
  ['Mary asked, "did John leave?"', 'Mary asked , "', "quote-capital", "大文字"],
  ['Mary said, “I am happy”', "Mary said , “ I am happy", "quote-endmark", "文末記号"],
  ['Mary said "I am happy."', "Mary said", "quote-boundary", "コンマ"],
  ['Mary asked, "Did John leave."', 'Mary asked , " Did John leave', "quote-endmark", "疑問文"],
  ['Mary said, "I am happy.”', 'Mary said , " I am happy . ”', "quote-close", "引用符"],
  ['Mary told John, "Did John leave?"', 'Mary told John , " Did John leave ?', "quote-kind", "ask"],
  ["Mary asked whether did John leave.", "Mary asked whether", "embedded-order", "whether"],
  ["Whoever comes first win.", "Whoever comes first", "finite-verb", "三人称単数"],
  ["I will read whatever does Mary recommend.", "I will read whatever", "ever-site", "倒置"],
  ["I will read whichever a book Mary chooses.", "I will read whichever", "ever-noun", "冠詞なし"],
  ["I will examine no matter what Mary recommends.", "I will examine no matter", "no-matter-np", "譲歩節"],
  ["Whatever happens I will stay.", "Whatever happens", "ever-comma", "コンマ"],
  ["No matter what happens I will stay.", "No matter what happens", "ever-comma", "コンマ"],
  ["She reads!", "", "exclamation-start", "What"],
  ["Don't left.", "Don't", "imperative-base", "原形"],
  ["Please do not leaves!", "Please do not", "imperative-base", "原形"],
  ['Mary told John, "Don\'t examine yourselves."', 'Mary told John , " Don\'t examine yourselves .', "command-number", "聞き手"],
  ["What a good news!", "What", "what-degree", "不可算名詞"],
  ["How a good book it is!", "How", "how-degree", "形容詞"],
  ["How difficult a problem it is?", "How difficult a problem", "degree-order", "直接疑問文"],
  ["What a good book is it!", "What a good book", "degree-order", "主語"],
  ["I know how difficult is it.", "I know how difficult", "degree-order", "間接疑問文"],
  ["John is older as Mary.", "John is older", "comparison-than", "than"],
  ["John is as old than Mary.", "John is as old", "comparison-as", "原級"],
  ["John is more older than Mary.", "John is more", "comparison-degree", "重ねません"],
  ["John runs more faster than Mary.", "John runs more", "comparison-degree", "重ねません"],
  ["This is one of the oldest book.", "This is one of the oldest", "rank-number", "複数形"],
  ["John has fewer water.", "John has fewer", "quantity-number-error", "less water"],
  ["John reads more books than Mary do.", "John reads more books than Mary", "comparison-aux", "does"],
  ["John reads more books than her does.", "John reads more books than", "comparison-case", "主格"],
  ["John is older than Mary does.", "John is older than Mary", "comparison-aux", "be"],
  ["The more John reads, Mary learns.", "The more John reads", "paired-comparison", "コンマ"],
  ["Never I have seen such a thing.", "Never", "negative-inversion", "倒置"],
  ["Mary does leaves.", "Mary does", "emphatic-verb", "原形"],
  ["It was John saw Mary.", "It was John", "cleft-subject-marker", "who"],
  ["It was John whom saw Mary.", "It was John whom", "cleft-subject-marker", "節の主語"],
  ["It was the book who Mary read.", "It was the book", "cleft-person", "that"],
  ["It was John who Mary saw him.", "It was John who Mary saw him", "required-gap", "空所"],
  ["John has enough book.", "John has enough", "enough-position", "複数名詞"],
  ["John is enough old to read this book.", "John is enough old", "enough-position", "old enough"],
  ["This is such a good news.", "This is such a good", "such-article", "不可算名詞"],
  ["This is so a good book.", "This is so", "degree-article", "so good a book"],
  ["John is as good a teacher than her.", "John is as good a teacher", "standard-as", "もう一つの as"],
  ["John is no less a scientist as Mary.", "John is no less a scientist", "standard-than", "than"],
  ["If I were a teacher, I will leave.", "If I were a teacher , I", "remote-consequent", "would"],
  ["Mary will leave if she were tired.", "Mary", "remote-consequent", "would"],
  ["I'd leaves.", "I'd", "contracted-d", "過去分詞"],
  ["If Mary were tired John would leave.", "If Mary were tired", "conditional-comma", "コンマ"],
  ["Mary must leaves.", "Mary must", "selected-verb", "原形"],
  ["Mary should have leave.", "Mary should have", "selected-verb", "過去分詞"],
  ["Ought Mary leave?", "Ought Mary", "infinitive-to", "to"],
  ["Mary needs leave.", "Mary needs", "infinitive-to", "to"],
  ["It is difficult that Mary reads the book.", "It is difficult", "infinitival-evaluation", "不定詞節"],
  ["It is clear that her reads the book.", "It is clear that", "finite-case", "主格"],
  ["They make Mary to see it.", "They make Mary", "event-start", "原形"],
  ["I saw him to cross the street.", "I saw him", "event-start", "分詞"],
  ["Mary was made see it.", "Mary was made", "passive-start", "to"],
  ["He was seen cross the street.", "He was seen", "passive-start", "to"],
  ["Mary saw the book easy.", "Mary saw the book", "missing-as", "as"],
  ["Mary finds the book as easy.", "Mary finds the book", "unexpected-as", "as"],
  ["I believe he to be a teacher.", "I believe", "ecm-case", "目的格"],
  ["I believe that him is a teacher.", "I believe that", "finite-case", "主格"],
  ["Mary left, not examine John.", "Mary left , not", "participle-start", "分詞節"],
  ["Mary left, examining.", "Mary left , examining", "required-object", "目的語"],
  ["I’ll reads this book.", "I’ll", "selected-verb", "原形"],
  ["I've reading this book.", "I've", "selected-verb", "過去分詞"],
  ["Doesn’t he reads this book?", "Doesn’t he", "selected-verb", "原形"],
  ["They’s happy.", "", "finite-verb", "三人称複数"],
  ["Don't he read this book?", "Don't", "negative-agreement", "三人称単数"],
  ["Which book doesn't they read?", "Which book doesn't", "negative-agreement", "三人称複数"],
  ["He don't read this book.", "He", "finite-verb", "三人称単数"],
  ["Reading books are fun.", "Reading books", "finite-verb", "なら is"],
  ["I do not mind he reading books.", "I do not mind", "gerund-start", "him reading"],
  ["John sleeps", "John sleeps", "final-punctuation", "ピリオド"],
  ["she examines him.", "", "initial-capital", "大文字"],
  ["She  examines him.", "She", "single-space", "スペース"],
  ["This are a book.", "This", "finite-verb", "なら is"],
  ["This is a books.", "This is a", "noun-tail", "単複"],
  ["Does John reads this book?", "Does John", "selected-verb", "原形"],
  ["She examines.", "She examines", "required-object", "目的語"],
  ["John is easy to persuade him.", "John is easy to persuade him", "required-gap", "空所"],
  ["John is difficult for Mary to see him.", "John is difficult for Mary to see him", "required-gap", "空所"],
  ["John is difficult for she to see.", "John is difficult for", "object-np", "目的格"],
  ["John is difficult Mary to see.", "John is difficult", "to-or-for", "for"],
  ["John is difficult for Mary see.", "John is difficult for Mary", "infinitive-to", "to"],
  ["For he to leave is important.", "For", "object-np", "目的格"],
  ["I have a book for him to read it.", "I have a book for him to read it", "required-gap", "空所"],
  ["The student which sleeps is happy.", "The student", "relative-marker", "who"],
  ["The book written by she is old.", "The book written by", "object-np", "目的格"],
  ["The boy examining is happy.", "The boy examining", "required-object", "目的語"],
  ["The boys reading a book is happy.", "The boys reading a book", "finite-verb", "なら are"],
  ["Does John know which book did Mary read?", "Does John know which book", "embedded-order", "間接疑問文"],
]) {
  const [tag, detail] = P.parse(sentence);
  assert.equal(tag, "rejected", sentence);
  assert.equal(detail[1].join(" "), prefix, sentence);
  assert.equal(detail[3][0], kind, sentence);
  assert.ok(viewer.explain(detail).includes(tip), sentence);
}
assert.deepEqual(P.parse("She glorps him."), ["unknown-word", "glorps"]);

// Every example in the chapter browser must be usable offline, including
// phrase-only entries and the intentional word-order error.
const headings = new Set();
let buttons = 0;
for (const [title, items] of chapters) {
  assert.ok(title && !headings.has(title) && items.length, title);
  headings.add(title);
  const labels = new Set();
  for (const [label, text] of items) {
    assert.ok(label && !labels.has(label) && text, title + " / " + label);
    labels.add(label);
    buttons++;
    if (!/[.?!]["”]?$/.test(text)) assert.ok(viewer.phrases(text).some((p) => p.text === text), text);
    else assert.equal(P.parse(text)[0], label === "倒置の誤り" ? "rejected" : "analyses", text);
  }
}
console.log(`Checked ${buttons} examples in ${headings.size} chapters.`);

// Exercise the adapter for every analysis of the quoted examples,
// including readings that are ambiguous or semantically implausible.
const examples = readFileSync(new URL("../test/Positive.agda", import.meta.url), "utf8");
const sentences = new Set([...examples.matchAll(/"([A-Z](?:[^"\\\n]|\\.)*[.?!](?:\\"|”)?)"/g)]
  .map((m) => m[1].replaceAll('\\"', '"')));
assert.ok(sentences.has('Mary said, "I am happy."'));
let count = 0;
for (const sentence of sentences) {
  const [tag, candidates] = P.parse(sentence);
  if (tag === "unknown-word") continue;
  if (tag === "rejected") {
    assert.doesNotMatch(viewer.explain(candidates), /undefined/, sentence);
    continue;
  }
  assert.equal(tag, "analyses", sentence);
  assert.ok(candidates.length, sentence);
  for (const analysis of candidates) {
    assert.equal(P.reproduce(analysis), sentence);
    assert.equal(viewer.spellings(analysis).original, sentence);
    const tree = view(analysis);
    assert.doesNotMatch(JSON.stringify(tree), /undefined/, sentence);
    count++;
  }
}
console.log(`Rendered ${count} trees from Positive.agda.`);
