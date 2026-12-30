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

function checkTree(sentence, pattern, expected) {
  const tree = view(unique(sentence, pattern));
  assert.ok(tree.name.endsWith(pattern), sentence);
  const visit = (node) => [[node.name, node.word], ...node.children.flatMap(visit)];
  const labels = visit(tree);
  for (const [label, word] of expected) {
    assert.ok(
      labels.some(([l, w]) => l === label && w === word),
      sentence + " / " + label,
    );
  }
}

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
  ["動詞 V", "persuade"],
  ["目的語 O の空所", "← John"],
]);
checkTree("Which book does John know that Mary read?", "SVO", [
  ["疑問句・目的語", "Which book"],
  ["接続詞", "that"],
  ["目的語 O の空所", "← which book"],
]);
checkTree("They gave Mary a book.", "SVOO", [
  ["間接目的語 O₁", "Mary"],
  ["直接目的語 O₂・名詞句", "a book"],
]);
checkTree("They made Mary a teacher.", "SVOC", [
  ["目的語 O", "Mary"],
  ["目的格補語 C・名詞句", "a teacher"],
]);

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

// Exercise the adapter for every analysis of the quoted examples,
// including readings that are ambiguous or semantically implausible.
const examples = readFileSync(new URL("../test/Positive.agda", import.meta.url), "utf8");
const sentences = new Set([...examples.matchAll(/"([A-Z][^"\n]+[.?])"/g)].map((m) => m[1]));
let count = 0;
for (const sentence of sentences) {
  const [tag, candidates] = P.parse(sentence);
  if (tag !== "analyses") continue;
  for (const analysis of candidates) {
    assert.equal(L.linearize(analysis[1])(analysis[2]), sentence);
    const tree = view(analysis);
    assert.doesNotMatch(JSON.stringify(tree), /undefined/, sentence);
    count++;
  }
}
console.log(`Rendered ${count} trees from Positive.agda.`);
