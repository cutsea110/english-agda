import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import viewer from "./view.mjs";

const { P, L, mainPattern, view } = viewer;

function unique(sentence, pattern) {
  const [tag, candidates] = P.parse(sentence);
  assert.equal(tag, "analyses", sentence);
  assert.equal(candidates.length, 1, sentence);
  const analysis = candidates[0];
  assert.equal(mainPattern(analysis), pattern, sentence);
  assert.equal(L.linearize(analysis[1])(analysis[2]), sentence);
  return analysis;
}

function labelsOf(tree) {
  return [[tree.name, tree.word], ...tree.children.flatMap(labelsOf)];
}

function checkTree(sentence, pattern, expected) {
  const tree = view(unique(sentence, pattern));
  assert.ok(tree.name.endsWith(pattern), sentence);
  const labels = labelsOf(tree);
  for (const [label, word] of expected) {
    assert.ok(
      labels.some(([l, w]) => l === label && w === word),
      sentence + " / " + label,
    );
  }
}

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

checkTree("To live is to learn.", "SVC", [
  ["主語 S・名詞的用法", "To"],
  ["主格補語 C・名詞的用法", "to"],
]);
checkTree("I have a book to read.", "SVO", [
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

// Check form selection independently of how plausible an aspect is
// in a given context, including the rare perfect progressive passive.
const sites = [
  ["SVC", (v) => "To " + v + " is important."],
  ["SVC", (v) => "For her to " + v + " is important."],
  ["SVC", (v) => "The goal is to " + v + "."],
  ["SVO", (v) => "John wants to " + v + "."],
  ["SV", (v) => "John came to " + v + "."],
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
  ["a sleeping boy", "a sleeping boy", "is"],
  ["the boys reading a book", "the boys reading a book", "are"],
  ["the book written by Mary", "the book written by Mary", "is"],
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
    [`They call this ${object}.`, "SVOC", (tree) => tree[3][3]],
  ];
  for (const [sentence, pattern, pick] of positions) {
    assert.deepEqual(pick(unique(sentence, pattern)[1]), reference, sentence);
  }
}
console.log(`Checked ${forms.length} NP forms in 8 positions.`);

for (const [sentence, prefix, kind, tip] of [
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

// Exercise the adapter for every analysis of the quoted examples,
// including readings that are ambiguous or semantically implausible.
const examples = readFileSync(new URL("../test/Positive.agda", import.meta.url), "utf8");
const sentences = new Set([...examples.matchAll(/"([A-Z][^"\n]+[.?])"/g)].map((m) => m[1]));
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
    assert.equal(L.linearize(analysis[1])(analysis[2]), sentence);
    const tree = view(analysis);
    assert.doesNotMatch(JSON.stringify(tree), /undefined/, sentence);
    count++;
  }
}
console.log(`Rendered ${count} trees from Positive.agda.`);
