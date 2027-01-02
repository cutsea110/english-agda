// A display adapter for the 2.9.0 JS representation of English.Parse.
import P from "../_build/tree-demo/jAgda.English.Parse.mjs";
import M from "../_build/tree-demo/jAgda.English.Morphology.mjs";
import L from "../_build/tree-demo/jAgda.English.Linearize.mjs";
import Clause from "../_build/tree-demo/jAgda.English.Clause.mjs";
import Conditionals from "../_build/tree-demo/jAgda.English.Conditionals.mjs";
import Modals from "../_build/tree-demo/jAgda.English.Modals.mjs";
import Speech from "../_build/tree-demo/jAgda.English.Speech.mjs";
import Patterns from "../_build/tree-demo/jAgda.English.Patterns.mjs";
import Syntax from "../_build/tree-demo/jAgda.English.Syntax.mjs";
import Nominal from "../_build/tree-demo/jAgda.English.Nominal.mjs";
import Lexicon from "../_build/tree-demo/jAgda.English.Lexicon.mjs";
import Verbs from "../_build/tree-demo/jAgda.English.Verbs.mjs";

const mainPattern = (analysis) => Patterns["main-pattern"](analysis)[0];
const F = Object.values(M).find((x) => x["binary-form"]);
const tag = (x) => x?.[0],
  node = (name, word = "", children = [], kind = "") => ({
    name,
    word,
    children: children.filter(Boolean),
    kind,
  });
const sub = ["nominative"],
  obj = ["accusative"],
  decl = ["declarative"],
  question = ["interrogative"];
const npText = (x, c = obj) => L["np-form"](null)(c)(x);
const head = (v) => Syntax.head(null)(null)(v);
const conc = (x) => M["subject-concord"](null)(x);
const cap = (s, isInitial) => (isInitial ? L.capitalize(s) : s);
const modalWord = (i) => tag(i[3]) === "with-modal" ? M["modal-form"](i[1])(i[3][1]) : "";

// The candidate meanings and the scope of not come from Agda. A single
// parse can have multiple readings without duplicating the syntax tree.
function modalInfo(i, v, mood, main) {
  const candidates = main ? Patterns["main-readings"](main) : Modals["modal-readings"](null)(null)(mood)(i)(v);
  if (!candidates.length) return null;
  const word = modalWord(i) || (tag(v) === "bare-dare" ? "dare" : {
    haveToV: "have to", needToV: "need to", ableA: "be able to", dareV: "dare to",
  }[tag(v.at(-3))]);
  return {
    word,
    readings: candidates.map(([, use, time, negation]) => ({
      use: tag(use), time: tag(time), negation: tag(negation),
    })),
  };
}

const inflName = (i) =>
  [
    modalWord(i) || (tag(i[1]) === "past" ? "過去" : "現在"),
    tag(i[2]) === "negative" ? "否定" : "",
    { progressive: "進行", perfect: "完了", "perfect-progressive": "完了進行" }[tag(i[4])],
  ]
    .filter(Boolean)
    .join("・");
function conditionName(i, marked) {
  if (tag(i[1]) !== "past" || modalWord(i)) return inflName(i);
  const aspect = tag(i[4]);
  const tense = marked ? "仮定法 were" :
    aspect === "perfect" || aspect === "perfect-progressive" ? "過去完了形" : "過去形";
  return [tense, tag(i[2]) === "negative" && "否定",
    (aspect === "progressive" || aspect === "perfect-progressive") && "進行"].filter(Boolean).join("・");
}

function frontedPhrase(label, pp, v, path, object, direct) {
  const complement = tag(path) === "simple-path" ? object :
    node("前置詞の目的語・名詞句", M["path-form"](path) + object.word, [
      node("冠詞", "the"), node("名詞・単数", M["rank-noun"](["singular"])(path[1])),
      node("名詞に続く前置詞句", "of", [object], "phrase"),
    ], "noun");
  return node(label, cap(pp, direct), [node("前置詞", cap(M["prep-word"](v), direct)), complement], "phrase");
}

function relativeClause(x, target) {
  const [, h, use, , i, r] = x;
  const title = tag(use) === "supplementary" ? "関係節・非制限用法" : "関係節";
  const site = (word, d) => dependency(title, word, i, d, false, target, conc(x));
  const clause = (intro, body, v) =>
    node(clauseLabel(title, v), inflName(i), [intro, ...body], "clause");
  switch (tag(r)) {
    case "marked": return site(M["relative-form"](h)(r[2]), r[3]);
    case "nonrestrictive": return site(M["supplement-marker"](h), r[2]);
    case "contact":
    case "objective-whom":
      return site(tag(r) === "contact" ? "" : "whom", ["object-site", ...r.slice(-5)]);
    case "predicative": {
      const [, , m, y] = r, word = M["declarative-prefix"](m).join("");
      return node(title + "・SVC", inflName(i), [
        node((word ? "関係詞" : "関係詞省略") + "・主格補語 C", word || "∅", [], word ? "gap" : "implicit"),
        np("主語 S", y, sub),
        node("動詞 V・be", L["copula-words"](i)(conc(y)[1]).join(" "), [], "verb"),
        node("主格補語 C の空所", "← " + target, [], "gap"),
      ], "clause");
    }
    case "fronted-pp": {
      const [v, path, y] = r.slice(-3), pp = M["fronted-form"](h)(v)(path);
      const intro = frontedPhrase("前置した前置詞句", pp, v, path,
        node("関係詞・前置詞の目的語", M["prep-relative"](h), [], "gap"), false);
      return node(title, inflName(i), [intro,
        ...finite(y, ["prep-gap", v], i, false, false, pp, true, null, { frontedPP: true })], "clause");
    }
    case "whose-relative": {
      const [number, modifier, noun, d] = r.slice(-4);
      return nominalClause(title, ["whose", number, modifier, noun], i, d, false, target);
    }
    case "adverb-relative": {
      const [a, y, v] = r.slice(-3);
      const intro = node("関係副詞・" + (tag(a) === "whereR" ? "場所" : "時"), M["relative-adverb"](a));
      return clause(intro, finite(y, v, i, false, false), v);
    }
    default: throw Error("Unknown relative clause " + tag(r));
  }
}

function amountParts(c, modifier, noun) {
  return [
    tag(modifier) === "modified" && node("形容詞", M["adjective-form"](modifier[1])),
    node(tag(c) === "mass" ? "不可算名詞" : "名詞・複数", M["amount-body"](c)(["plain"])(noun)),
  ];
}

function np(label, x, c = obj, first = false, owner = "一般の人") {
  if (tag(x) === "and-np") {
    const role = tag(c) === "nominative" ? "主格" : "目的格";
    const part = (name, y, initial) => np(tag(y) === "pro" ? name + "・" + role : name, y, c, initial, owner);
    const result = node((label ? label + "・" : "") + "名詞句の等位接続", cap(npText(x, c), first), [
      part("左の名詞句", x[1], first),
      node("等位接続詞", M["connector-form"](["coordinate", ["andC"]])),
      part("右の名詞句", x[2], false),
    ], "noun");
    const [, agreement, reflexive] = conc(x);
    result.joined = { role, person: tag(agreement[1]), reflexive };
    return result;
  }
  if (tag(x) === "relative-np") {
    const a = x[3];
    const base = tag(a) === "name-head" ? ["fixed", a[1]] :
      [tag(a) === "of-head" ? "of-noun" : "common", ...a.slice(2)];
    const antecedent = np(label, base, c, first, owner);
    const relative = relativeClause(x, antecedent.word);
    relative.relativeTarget = antecedent.word;
    antecedent.children.push(relative);
    return antecedent;
  }
  if (tag(x) === "apposed") {
    const app = x[3], order = tag(Nominal["apposition-order"](app));
    const integrated = order === "identifying", nameFirst = order === "added-description";
    const name = node(integrated ? "人を特定する名前" : nameFirst ? "固有名詞" : "補足・名前", M["fixed-form"](x[1]));
    const description = np(nameFirst ? "補足" : "人を表す句", Syntax["appositive-np"](app), c, first && !nameFirst);
    const comma = node("コンマ", ",");
    const parts = nameFirst ? [name, comma, description] : [description, !integrated && comma, name];
    const role = integrated ? "限定同格" : "補足同格";
    return node(label ? label + "・" + role : role, cap(npText(x, c), first), parts, "noun");
  }
  if (tag(x) === "free-relative")
    return everNominal(label ? label + "・自由関係節" : "自由関係節", ["suffix-ever"], x[1], x[2], x[3], first);
  if (tag(x) === "ing-subject") return nominalIng(label, x[1], M.generic, "一般の人", first);
  if (tag(x) === "to-subject") return nominalTo(label + "・名詞的用法", x[1], first);
  const name = cap(M["np-head"](null)(c)(x), first),
    parts = [];
  if (["possessed", "activity-name"].includes(tag(x))) {
    const [owner, noun] = name.split(" ");
    label += "・名詞句";
    parts.push(node("所有格", owner), node("名詞・単数", noun));
  }
  if (["this-one", "that-one"].includes(tag(x))) label += "・代用表現";
  if (tag(x) === "ranked") {
    const [, n, , rank, adj, noun, domain] = x;
    label += "・名詞句";
    parts.push(node(tag(rank) === "one-of" ? "集合の中の一つ" : "冠詞",
      cap(M["rank-prefix"](null)(null)(rank), first)),
      node("最上級", M["superlative-form"](adj)),
      node(tag(n) === "plural" ? "名詞・複数" : "名詞・単数", M["rank-noun"](n)(noun)),
      domainNode(domain));
  }
  if (tag(x) === "amount-noun") {
    const [, c, q, m, noun] = x;
    label += "・名詞句";
    parts.push(node("数量の比較", cap(M["quantity-form"](null)(q), first)));
    parts.push(...amountParts(c, m, noun));
  }
  if (tag(x) === "article-noun") {
    const degree = x[1], words = name.split(" ");
    label += "・名詞句";
    if (tag(degree) === "noLessArt") parts.push(node("比較を修飾する no", words.shift()), node("比較級", words.shift()));
    else parts.push(node("程度副詞・冠詞の前", words.shift()), node("形容詞", words.shift()));
    parts.push(node("冠詞", words.shift()), node("名詞・単数", words.shift()));
    if (["asArt", "noLessArt"].includes(tag(degree)))
      parts.push(node("比較の基準", tag(degree) === "asArt" ? "as" : "than", [np("比較対象", degree.at(-1))]));
  }
  if (["common", "of-noun", "with-content", "with-noun", "to-modified", "pre-modified", "post-modified"].includes(tag(x))) {
    const words = name.split(" "),
      d = tag(x[3]);
    label += "・名詞句";
    if (["allThe", "bothThe", "halfThe"].includes(d)) {
      parts.push(node("前位限定詞", words.shift()), node("冠詞", words.shift()));
    } else if (d === "suchD") {
      parts.push(node("前位限定詞・such", words.shift()));
      if (tag(x[1]) === "count" && tag(x[2]) === "singular") parts.push(node("冠詞", words.shift()));
    } else if (d === "noD" || d === "noSuchD") {
      parts.push(node("否定の限定詞", words.shift()));
      if (d === "noSuchD") parts.push(node("種類を表す such", words.shift()));
    } else if (d === "enoughMass" || d === "enoughPlural") {
      parts.push(node("数量を表す限定詞", words.shift()));
    } else if (!["bareMass", "barePlural"].includes(d)) {
      const article = ["aD", "theD", "thePluralD"].includes(d);
      parts.push(node(article ? "冠詞" : "限定詞", words.shift()));
    }
    if (tag(x[4]) === "modified") parts.push(node("形容詞", words.shift()));
    if (tag(x) === "pre-modified") {
      const source = tag(Lexicon["pre-source"](x[4]));
      const labels = {
        "active-ing": "現在分詞・前置修飾",
        "passive-en": "過去分詞・前置修飾（受動）",
        "result-en": "過去分詞・前置修飾（自動詞）",
      };
      parts.push(node(labels[source], words.shift(), [], "verb"));
    }
    parts.push(
      node(
        tag(x[1]) === "mass" ? "不可算名詞" : tag(x[2]) === "plural" ? "名詞・複数" : "名詞・単数",
        words.join(" "),
      ),
    );
  }
  if (tag(x) === "with-content") {
    const [marker, , y, i, v] = x[6].slice(-5);
    parts.push(embeddedClause("名詞の内容節", M["declarative-prefix"](marker).join(""), y, i, v));
  }
  if (tag(x) === "of-noun") parts.push(node("名詞に続く前置詞句", "of", [np("前置詞の目的語", x[6])], "phrase"));
  if (tag(x) === "post-modified") parts.push(participle(x[6], x, name));
  if (tag(x) === "to-modified") {
    const modifier = x[6],
      [aspect, vp] = modifier.slice(-2);
    if (tag(modifier) === "subject-modifier") {
      parts.push(nonfinite("形容詞的用法・名詞が主語", aspect, vp, conc(x), name));
    } else {
      parts.push(
        toPhrase("形容詞的用法・名詞が目的語", modifier.at(-3), aspect, vp, {
          fallback: owner,
          gapWord: name,
        }),
      );
    }
  }
  if (tag(x) === "with-noun") parts.push(node("名詞を修飾", "with", [np("前置詞の目的語", x[6])], "phrase"));
  if (tag(x) === "pro") {
    const demonstrative = ["thisP", "thatP", "theseP", "thoseP"].includes(tag(x[1]));
    label += demonstrative ? "・指示代名詞" : "・人称代名詞";
    if (demonstrative || /^you/i.test(name)) label += tag(conc(x)[1][2]) === "plural" ? "・複数" : "・単数";
  }
  if (tag(x) === "there") label += "（形式主語）";
  if (tag(x) === "it") label += "（天候の it）";
  if (tag(x) === "anticipatory-it")
    label = label === "主語 S" ? "形式主語 S（外置）" :
      label === "目的語 O" ? "形式目的語 O（外置）" : label + "（外置の it）";
  const result = node(label.replace(/^・/, "") || "名詞句", name, parts, "noun");
  if (tag(x) === "common" && tag(x[3]) === "everyD" && tag(x[4]) === "plain" &&
      tag(x[5]) === "unitN" && tag(x[5][1]) === "temporal" && label.startsWith("目的語 O"))
    result.intervalObject = true;
  if (tag(x) === "pro") result.pronoun = tag(x[1]);
  return result;
}
function degreePhrase(p, label, first, marker = null) {
  const form = marker ? M["ever-degree-form"](marker)(p)(null) : M["front-degree-form"](p);
  const text = cap(form, first), words = text.split(" "), parts = [];
  if (tag(p) === "whatArt") {
    parts.push(node("感嘆の what", words.shift()));
    if (tag(p[3]) === "oneCount") parts.push(node("冠詞", words.shift()));
    if (tag(p[4]) === "modified") parts.push(node("形容詞", words.shift()));
    parts.push(node(tag(p[1]) === "mass" ? "不可算名詞" : tag(p[2]) === "plural" ? "名詞・複数" : "名詞・単数", words.shift()));
  } else if (tag(p) === "howAdj" || tag(p) === "howAdv") {
    parts.push(node(tag(marker) === "suffix-ever" ? "程度副詞の however" : "程度副詞の how", words.shift()), node(tag(p) === "howAdj" ? "形容詞" : "様態副詞", words.shift()));
  } else {
    parts.push(node("程度副詞・冠詞の前", words.shift()), node("形容詞", words.shift()),
      node("冠詞", words.shift()), node("名詞・単数", words.shift()));
  }
  return node(label, text, parts, "phrase");
}

function measureNode(label, m) {
  const [, n, unit] = m;
  const number = tag(Nominal["numeral-number"](n)) === "singular" ? "単数" : "複数";
  return node(label, M["measure-form"](null)(m), [
    node("数詞", M["numeral-form"](n)), node("単位・" + number, M["unit-form"](null)(n)(unit)),
  ], "phrase");
}

function spanNode(role, form, m) {
  if (tag(form) === "bare-span") return measureNode("副詞的目的格・" + role, m);
  return node("前置詞句・" + role, M["span-form"](null)(form)(m),
    [node("前置詞", "for"), measureNode("前置詞の目的語・数量句", m)], "phrase");
}

// Phrase entry points return lists, independently of sentence ParseResult.
function phrases(input) {
  const measures = P["parse-measure"](input);
  if (measures.length) return measures.map((p) => {
    const unit = { temporal: "時間", spatial: "長さ", monetary: "金額" }[tag(p[1])];
    const tree = measureNode("数量句・" + unit, p[2]);
    return { raw: p, text: tree.word, tree };
  });
  const front = P["parse-front-degree"](input);
  if (front.length) return front.map((p) => {
    const label = tag(p) === "howeverArt" ? "譲歩節の冒頭の句" :
      tag(p) === "whatArt" ? "感嘆表現の句" : "感嘆・疑問の句";
    const tree = degreePhrase(p, label, false);
    return { raw: p, text: tree.word, tree };
  });
  return P["parse-np"](input).map((x) => ({
    raw: x, text: npText(x, sub), tree: np("", x, sub),
  }));
}

function finite(subject, v, i, invert, first, fill = "", subjectNode = true, binder = null, options = {}) {
  const b = binder || conc(subject);
  const mood = invert ? question : decl;
  const layout = options.frequency ? L["frequency-layout"](options.position)(options.frequency) :
    options.were ? L["were-layout"] : L["body-layout"](mood);
  const [, front, after, f] = options.emphatic
    ? L["emphatic-layout"](i[1])(b[1]) : layout(i)(head(v))(b[1]);
  const children = [], group = [];
  const modal = modalWord(i);
  const frequency = options.frequency && M["frequency-words"](options.frequency)([]);
  if (front.length) {
    if (frequency) children.push(node("否定の副詞句", L.capitalize(frequency.join(" "))));
    const label = modal ? "前置した法助動詞" :
      frequency && ["do", "does", "did"].includes(front[0]) ? "倒置の do" : "前置した定形動詞";
    children.push(node(label, cap(front.join(" "), first && !frequency), [], "verb"));
  }
  if (subjectNode) children.push(np("主語 S", subject, sub, first && !front.length));
  if (options.emphatic) {
    group.push(node("強調の do", after[0], [], "verb"));
  } else if (modal || frequency) {
    const words = [...after];
    if (!front.length) {
      // In mid position the adverb follows the first auxiliary, if present.
      if (!frequency || words.length > frequency.length) {
        const label = modal ? "法助動詞" : ["perfect", "perfect-progressive"].includes(tag(i[4])) ?
          "完了の助動詞" : tag(head(v)) === "linking" ? "動詞 V・be" : "助動詞・be";
        group.push(node(label, words.shift(), [], "verb"));
      }
      if (frequency) group.push(node("頻度の副詞", words.splice(0, frequency.length).join(" ")));
    }
    if (words[0] === "not") group.push(node("否定", words.shift()));
    if (words[0] === "to") group.push(node("不定詞の標識", words.shift()));
    if (words[0] === "have") group.push(node("完了の助動詞", words.shift(), [], "verb"));
    if (words.length) group.push(node("助動詞・be", words.join(" "), [], "verb"));
  } else if (!front.length && ["perfect", "perfect-progressive"].includes(tag(i[4]))) {
    const [have, ...words] = after;
    group.push(node("完了の助動詞", have, [], "verb"));
    if (words[0] === "not") group.push(node("否定", words.shift()));
    if (words.length) group.push(node("助動詞・be", words.join(" "), [], "verb"));
  } else if (after.length) {
    const label = options.were ? "仮定法の be" :
      tag(head(v)) === "linking" && !front.length ? "動詞 V・be" : "助動詞・否定";
    group.push(node(label, after.join(" "), [], "verb"));
  }
  group.push(...predicate(v, b, i[1], f, fill, subject ? npText(subject, sub) : fill, subject, options.frontedPP));
  const vp = node("動詞句 VP", "", group, "phrase");
  if (tag(v) === "copular-to") {
    const [, actor, form] = v[1].slice(-4);
    if (tag(actor) === "implicit-subject") {
      const marker = tag(form[1]);
      if (tag(i[2]) === "positive" && marker === "not-to") vp.copularNegation = "不定詞節の否定";
      if (tag(i[2]) === "negative" && marker === "plain-to") vp.copularNegation = "主節の否定";
    }
  }
  if (tag(v) === "control-s-to" && tag(v[2]) === "tryV")
    vp.tryNegation = { finite: tag(i[2]) === "negative", lower: tag(v[3][1]) !== "plain-to" };
  if (tag(v) === "situated") {
    const verb = group.find((n) => n.name === "動詞 V");
    if (verb) vp.placeSite = group.at(-1).word + " → " + verb.word;
  }
  const info = modalInfo(i, v, mood, options.main);
  if (info) vp.modal = info;
  // Compare only finite reports. A purpose infinitive has no tense
  // of its own, even when it contains a finite that-clause.
  const j = Speech["report-inflection"](null)(null)(v)[1];
  if (j && !modal && tag(i[4]) === "simple-aspect") {
    vp.report = Speech.sources(i[1])(j).map(([, use, original]) =>
      ({ use: tag(use), original: inflName(original), reported: inflName(j) }));
    if (tag(v) === "timed") vp.timeSite = "報告の時";
    else if (tag(v.at(-1)) === "timed") vp.timeSite = "内容の時";
  }
  children.push(vp);
  return children;
}
function clauseLabel(title, v) {
  const pattern = tag(Patterns["pattern-of"](null)(null)(v));
  return pattern === "other" ? title : title + "・" + pattern;
}
function adverbQuestion(title, i, body, direct) {
  const predicative = tag(body) === "be-site";
  const [q, x, v] = predicative ? [body[1], body[3]] : body.slice(2);
  const word = M["question-adverb"](q);
  const role = {
    whereQ: "場所", whenQ: "時", whyQ: "理由", howQ: predicative ? "状態" : "様態",
    howLongQ: "期間", howFarQ: "距離",
  }[tag(q)];
  const intro = node((["howLongQ", "howFarQ"].includes(tag(q)) ? "疑問句・" : "疑問副詞・") + role,
    cap(word, direct), [], "gap");
  intro.directAdverb = direct;
  const target = node(role + (predicative ? "を表す補語" : "の対応先"), "← " + word, [], "gap");
  if (predicative) {
    const [, front, after] = L["body-layout"](direct ? question : decl)(i)(["linking"])(conc(x)[1]);
    const simpleBe = tag(i[4]) === "simple-aspect" && !modalWord(i);
    return node(title, inflName(i), [
      intro,
      front.length && node(simpleBe ? "動詞 V・be" : "前置した助動詞", front.join(" "), [], "verb"),
      np("主語 S", x, sub),
      after.length && node(direct && simpleBe ? "否定" : "動詞 V・be", after.join(" "), [], "verb"),
      target,
    ], "clause");
  }
  const parts = finite(x, v, i, direct, false);
  if (tag(q) === "whyQ") parts.push(target);
  else parts.at(-1).children.push(target);
  return node(clauseLabel(title, v), inflName(i), [intro, ...parts], "clause");
}

function degreeClause(title, p, body, direct = false, first = true, marker = null) {
  const kind = tag(body), i = Clause["degree-inflection"](null)(body);
  const label = {
    "nominal-predicate": "前置した補語 C・名詞句",
    "adjectival-predicate": "前置した補語 C・形容詞句",
    "fronted-object": "前置した目的語 O",
    "fronted-manner": "前置した様態副詞句",
  }[kind];
  const phrase = degreePhrase(p, label, first, marker);
  const pattern = tag(Patterns["degree-pattern"](null)(body));
  const clause = node(pattern === "other" ? title : title + "・" + pattern, inflName(i), [phrase], "clause");
  const nominal = () => npText(Syntax["front-np"](p)(null));
  if (kind === "fronted-object" || kind === "fronted-manner") {
    const [x, , v] = body.slice(-3);
    clause.children.push(...finite(x, v, i, direct, false, kind === "fronted-object" ? nominal() : ""));
  } else {
    const [x, t] = body.slice(-2);
    const subject = np("主語 S", x, sub);
    const be = node("動詞 V・be", M["be-form"](t)(conc(x)[1])(["finite"]), [], "verb");
    const complement = kind === "nominal-predicate" ? nominal() : M["adjective-form"](p[1]);
    clause.children.push(...(direct ? [be, subject] : [subject, be]),
      node("主格補語 C の対応先", "← " + complement, [], "gap"));
  }
  return clause;
}

function siteLabel(d) {
  return tag(d) === "subject-site" ? "主語" : tag(d[2]) === "prep-object" ? "前置詞の目的語" : "目的語";
}

function siteClause(title, intro, i, d, direct, fill, binder) {
  const body = tag(d) === "subject-site"
    ? finite(null, d[1], i, false, false, fill, false, binder)
    : finite(d[4], d[5], i, direct, false, fill);
  return node(clauseLabel(title, d.at(-1)), inflName(i), [intro, ...body], "clause");
}

function nominalIntro(role, w, direct, target = "") {
  const text = cap(M["wh-nominal-form"](w), direct);
  if (tag(w) === "amount-wh") {
    const [, c, modifier, noun] = w;
    return node(role + "・数量の疑問句", text, [
      node(tag(c) === "count" ? "個数を尋ねる表現" : "量を尋ねる表現", cap(M["amount-question-form"](c), direct)),
      ...amountParts(c, modifier, noun),
    ], "noun");
  }
  const [, number, modifier, noun] = w;
  return node(role + (target ? "・所有格の関係詞" : "・所有格の疑問句"), text, [
    node("所有格", cap("whose", direct), target ? [node("所有者", "← " + target, [], "implicit")] : [], "gap"),
    tag(modifier) === "modified" && node("形容詞", M["adjective-form"](modifier[1])),
    node("名詞・" + (tag(number) === "plural" ? "複数" : "単数"), M["rank-noun"](number)(noun)),
  ], "noun");
}

function nominalClause(title, w, i, d, direct, target = "") {
  const role = { 主語: "主語 S", 目的語: "目的語 O" }[siteLabel(d)] || siteLabel(d);
  const intro = nominalIntro(role, w, direct, target);
  return siteClause(title, intro, i, d, direct, M["wh-nominal-form"](w), M["wh-nominal-concord"](w));
}

function whQuestion(title, i, body, direct) {
  const d = Syntax["wh-dependency"](body);
  if (tag(body) === "wh-site") {
    const w = body[1];
    return tag(w) === "simple-wh" ? dependency(title, w[1], i, d, direct) : nominalClause(title, w, i, d, direct);
  }
  if (tag(body) === "whom-site") {
    const intro = node("疑問句・" + siteLabel(d), cap("whom", direct), [], "gap");
    return siteClause(title, intro, i, d, direct, "whom");
  }
  const [, v, path, w, x] = body, pp = M["fronted-question-form"](v)(path)(w);
  const object = tag(w) === "simple-wh" ? node("前置詞の目的語", M["prep-wh-form"](w), [], "gap")
    : nominalIntro("前置詞の目的語", w, false);
  const intro = frontedPhrase("疑問句・前置した前置詞句", pp, v, path, object, direct);
  const vp = d.at(-1);
  return node(clauseLabel(title, vp), inflName(i), [intro,
    ...finite(x, vp, i, direct, false, pp, true, null, { frontedPP: true })], "clause");
}

function dependency(title, w, i, d, direct = false, relative = "", binder = null) {
  const label = siteLabel(d), word = relative ? w : M["wh-form"](w);
  const intro = relative
    ? node((word ? "関係詞・" : "関係詞省略・") + label, word || "∅", [], word ? "gap" : "implicit")
    : node("疑問句・" + label, cap(word, direct), [], "gap");
  return siteClause(title, intro, i, d, direct, relative || word, binder || M["wh-concord"](w));
}

function everNominal(title, marker, w, i, d, first) {
  const bare = tag(marker) === "no-matter";
  const fill = bare ? M["wh-form"](w) : M["ever-form"](marker)(w);
  const label = (bare ? "疑問詞" : "複合関係詞") + "・節内の" + siteLabel(d);
  const parts = [];
  if (tag(w) === "which") {
    const words = fill.split(" ");
    parts.push(node("限定詞", cap(words.shift(), first)));
    if (tag(w[2]) === "modified") parts.push(node("形容詞", words.shift()));
    parts.push(node(tag(w[1]) === "plural" ? "名詞・複数" : "名詞・単数", words.shift()));
  }
  const intro = node(label, cap(fill, first), parts, "gap");
  return siteClause(title, intro, i, d, false, fill, M["wh-concord"](w));
}

function nominalTo(label, clause, first = false) {
  const [actor, aspect, vp] = clause.slice(-3);
  return toPhrase(label, actor, aspect, vp, { first });
}

function toPhrase(label, actor, aspect, vp, { first = false, fallback = "一般の人", binder = M.generic, gapWord = "" }) {
  const x = tag(actor) === "for-subject" ? actor.at(-1) : null;
  return nonfinite(label, aspect, vp, x ? conc(x) : binder, x ? npText(x) : fallback, {
    gapWord,
    first,
    explicit: x,
  });
}

function nominalIng(label, clause, who, ref, first = false) {
  const actor = tag(clause) === "overt-ing-clause" ? clause[1] : null;
  return ingClause(label, actor, clause.at(-2), clause.at(-1), who, ref, first);
}

function ingClause(label, actor, aspect, vp, who, ref, first = false) {
  if (actor) {
    who = M["ing-concord"](actor);
    ref = npText(Syntax["personal-np"](actor[1]), sub);
  }
  return nonfinite(label + "・動名詞節", aspect, vp, who, ref, { ing: true, first, actor });
}

function nonfinite(
  label,
  aspect,
  vp,
  who,
  ref,
  { ing = false, bare = false, gapWord = "", first = false, explicit = null, actor = null, subjectNP = null, purposeIntro = null } = {},
) {
  // Infinitives and gerunds carry their own marker or polarity.
  // Bare forms and participles supply just the underlying aspect.
  const marked = tag(aspect) === "to-form", gerund = tag(aspect) === "ing-infl";
  const nf = [ing ? "ing-form" : "infinitive", marked || gerund ? aspect[2] : aspect],
    [, aux, form] = L["nonfinite-group"](nf)(head(vp));
  const parts = [explicit ? np("意味上の主語", explicit) : node("意味上の主語", ref, [], "implicit")];
  let intro = ing || bare ? "" : explicit ? "for" : "to";
  if (marked && (purposeIntro || explicit || tag(aspect[1]) !== "plain-to")) {
    if (purposeIntro) intro = M["purpose-intro"](purposeIntro);
    else if (!explicit) intro = "";
    L["to-words"](aspect[1]).forEach((word, index) =>
      parts.push(node(word === "not" ? "不定詞節の否定" : "不定詞の標識",
        cap(word, first && !intro && index === 0))));
  }
  if (gerund && tag(aspect[1]) === "negative") parts.push(node("動名詞節の否定", "not"));
  if (actor) {
    const form = tag(actor) === "genitive" ? "所有格" : tag(actor[1]) === "name-ref" ? "普通格" : "目的格";
    parts[0] = node("意味上の主語・" + form, cap(L["ing-actor-text"](actor), first), [], "noun");
  }
  if (aux.length) {
    const label = aux.length === 1 && ["have", "having"].includes(aux[0]) ? "完了の助動詞"
      : aux.length === 1 && tag(head(vp)) === "linking" ? "動詞 V・be" : "助動詞・be";
    parts.push(node(label, aux.join(" "), [], "verb"));
  }
  parts.push(...predicate(vp, who, ["present"], form, gapWord, ref, subjectNP));
  if (ing && first && !actor) parts[1].word = L.capitalize(parts[1].word);
  return node(label, cap(intro, first), parts, "clause");
}

function purposeNode(v, binder, subject, fill, first = false) {
  const [host, marker, aspect, body] = v.slice(-4);
  const form = ["to-form", Syntax["purpose-to"](null)(marker), aspect];
  const purposeIntro = tag(marker) === "extended-purpose" ? marker[1] : null;
  const purpose = nonfinite("副詞的用法・目的", form, body, binder, subject, { gapWord: fill, first, purposeIntro });
  if (tag(host) === "home-head") purpose.homeward = true;
  else {
    const valency = [tag(host) === "sv-head" ? "subject-only" : "direct-np"];
    const use = Verbs["host-use"](host[1]);
    purpose.host = tag(Verbs.VerbFrame.sense(Verbs["use-frame"](valency)(use)));
    if (purpose.host === "phoneSense") purpose.hasTarget = tag(host) === "svo-head";
  }
  return purpose;
}

function participle(part, x, ref, role) {
  const label = (form, voice) =>
    (role ? role + "・" + form : form + "・後置修飾") + "（" + voice + "）";
  if (tag(part) === "ing-part") {
    const [aspect, vp] = part.slice(-2);
    const form = tag(aspect) === "perfect-ing" ? "完了分詞" : "現在分詞";
    const voice = tag(head(vp)) === "passive-head" ? "受動" : "能動";
    return nonfinite(label(form, voice), aspect, vp, conc(x), ref, { ing: true });
  }
  // A reduced passive has no pronounced form of be.
  return node(label("過去分詞", "受動"), "", [
    node("意味上の主語", ref, [], "implicit"),
    ...predicate(part[1], conc(x), ["present"], ["participle"], "", ref),
  ], "clause");
}

function supplement(clause, matrix, first) {
  const absolute = tag(clause) === "absolute-part";
  const x = absolute ? clause.at(-3) : matrix;
  const [polarity, part] = clause.slice(-2);
  const t = participle(part, x, npText(x, sub), absolute ? "独立分詞構文" : "分詞構文");
  if (absolute) t.children[0] = np("分詞節の主語", x, sub, first);
  if (tag(polarity) === "negative") t.children.splice(1, 0, node("分詞節の否定", "not"));
  if (first && !absolute) t.children[1].word = L.capitalize(t.children[1].word);
  return t;
}

function agentNodes(agent) {
  return tag(agent) === "by-agent" ? [node("動作主", "by", [np("前置詞の目的語", agent[1])])] : [];
}

function implicitActor(r, binder, subject) {
  return Lexicon["implicit-actor"](null)(r)({ binder, fallback: subject })({});
}

function toughNode(role, args, target, options = {}) {
  const [adj, , actor, aspect, vp] = args;
  return node(role + "・Tough 構文", M["tough-form"](adj), [
    toPhrase("不定詞節", actor, aspect, vp, { ...options, gapWord: target }),
  ]);
}

function embeddedClause(label, connective, x, i, vp, fill) {
  return node(clauseLabel(label, vp), inflName(i), [
    connective ? node("接続詞", connective) : node("接続詞省略", "∅ (that)", [], "implicit"),
    ...finite(x, vp, i, false, false, fill),
  ], "clause");
}

function delayedNodes(clause, fill, objectActor = null) {
  const role = objectActor ? "真目的語" : "真主語";
  const complement = objectActor ? "目的格補語 C・形容詞" : "主格補語 C・形容詞";
  if (tag(clause) === "delayed-infinitive") {
    const [adj, actor, aspect, vp] = clause.slice(-4);
    return [
      node(complement, M["clause-adjective-form"](adj)),
      toPhrase(role + "・不定詞節", actor, aspect, vp, { ...objectActor, gapWord: fill }),
    ];
  }
  const [adj, marker, x, i, vp] = clause.slice(-5);
  return [
    node(complement, M["finite-adjective-form"](adj)),
    embeddedClause(role + "・定形節", M["declarative-prefix"](marker).join(""), x, i, vp, fill),
  ];
}

// A nominal standard and the subject of a reduced clause take
// different cases. Only the latter has its own finite auxiliary.
function standardNode(marker, standard, h, recover) {
  const [, y, t] = standard;
  if (tag(standard) === "nominal-standard")
    return node("比較の基準", marker, [np("比較対象", y)], "phrase");
  const finiteWord = L["standard-aux"](h)(t)(conc(y)[1]);
  return node("比較節", marker, [
    np("比較節の主語 S", y, sub),
    node(tag(h) === "linking" ? "比較節に残る be" : "比較節に残る助動詞", finiteWord, [], "verb"),
    node("比較節で省略した部分", "", recover(y, t), "implicit"),
  ], "clause");
}

function comparisonParts(c, base, higher) {
  switch (tag(c)) {
    case "equal-degree": return [node("同等比較", "as"), node("原級", base)];
    case "twice-equal": return [node("倍率", "twice"), node("同等比較", "as"), node("原級", base)];
    case "lesser": return [node("劣等比較", "less"), node("原級", base)];
    case "much-greater": return [node("比較級の強調", "much"), node("比較級", higher)];
    case "no-greater": return [node("比較を修飾する no", "no"), node("比較級", higher)];
    default: return [node("比較級", higher)];
  }
}

function domainNode(domain) {
  const words = M["domain-form"](domain).trim();
  return words && node("比較範囲", words, [], "phrase");
}

function scaleView(part, first) {
  const [kind, d, x, t, v] = part, i = Clause["simple-positive"](t);
  const degree = kind === "property-change" ? M["comparative-form"](d) :
    kind === "manner-change" ? M["adverb-higher"](d) : M["trend-form"](d);
  const label = { "property-change": "形容詞の比較級", "manner-change": "副詞の比較級",
    "amount-change": "数量・目的語", "extent-change": "程度" }[kind];
  const body = v ? finite(x, v, i, false, false, degree)
    : [np("主語 S", x, sub), node("動詞 V・be", M["be-form"](t)(conc(x)[1])(["finite"]), [], "verb"),
       node("主格補語 C の対応先", "← " + degree, [], "gap")];
  const title = first ? "第1節" : "第2節";
  return node(v ? clauseLabel(title, v) : title + "・SVC", inflName(i),
    [node("相関比較の the", first ? "The" : "the"), node(label, degree), ...body], "clause");
}

function predicate(v, b, t, f, fill, subject, subjectNP = null, frontedPP = false) {
  const k = tag(v),
    end = v.at(-1);
  const word = (fn, x, implicit = false) => {
    let g = F[fn + "-form"](t)(b[1])(f);
    return (implicit ? g(null) : g)(x);
  };
  const verb = (s) => ({ ...node("動詞 V", s, [], "verb"), form: tag(f) });
  const lexicalVerb = (fn, token) => {
    const result = verb(word(fn, token, fn === "predicator"));
    const valency = { "lexical-sv": "subject-only", "lexical-svo": "direct-np",
      "lexical-svoc": "object-and-nominal" }[tag(token)];
    if (valency) {
      const frame = Verbs["use-frame"]([valency])(token[1]);
      result.sense = tag(Verbs.VerbFrame.sense(frame));
      result.valency = valency;
    }
    return result;
  };
  const particle = (pair) => ({
    ...node("句動詞の不変化詞", M["particle-word"](pair), [], "phrase"),
    particleStem: F["particle-stem"](t)(b[1])(["bare"])(pair),
    sense: tag(Verbs.VerbFrame.sense(Verbs["use-frame"](["particle-np", pair[1]])(pair[2]))),
  });
  const particleHead = (pair) => verb(F["particle-stem"](t)(b[1])(f)(pair));
  const passiveHead = (action) => {
    const part = (word) => node("受動・過去分詞", word, [], "verb");
    const form = (fn, x) => F[fn](t)(b[1])(["participle"])(x);
    return tag(action) === "phrasal"
      ? [part(form("particle-stem", action[1])), particle(action[1])]
      : [part(form("binary-form", action))];
  };
  const comp = (x) => verb(word("complement", x, true));
  const gap = (label) => node(label + " の空所", "← " + (fill || "省略"), [], "gap");
  const child = (vp) => predicate(vp, b, t, f, fill, subject, subjectNP);
  switch (k) {
    case "possess":
    case "possess-gap":
      return [
        verb(F["have-form"](t)(b[1])(f)),
        k === "possess" ? np("目的語 O", v[1], obj, false, subject) : gap("目的語 O"),
      ];
    case "recurring": {
      const text = M["interval-form"](end);
      const [det, noun] = text.split(" ");
      return [...child(v[3]), node("副詞的目的格・頻度", text,
        [node("限定詞", det), node("名詞・単数", noun)], "phrase")];
    }
    case "lasting":
      return [...child(v[3]), spanNode("期間", v[4], end)];
    case "over-distance":
      return [verb(word("unary", v[1])), spanNode("距離", v[3], end)];
    case "measure-complement":
      return [verb(word("measure-verb", v[2], true)), measureNode("目的語 O・価格の数量補語", end)];
    case "homeward":
      return [verb(word("unary", Lexicon["home-verb"](v[1]))), node("方向を表す副詞", "home")];
    case "depictive": {
      const state = tag(end) === "secondary-adj"
        ? node("二次述語・形容詞", M["secondary-form"](end), [], "phrase")
        : np("二次述語", Syntax["secondary-np"](end[1])(end[2])(end[3]));
      state.children.unshift(node("意味上の主語", subject, [], "implicit"));
      return [...child(v[2]), state];
    }
    case "purpose-vp":
      return [...child(Syntax["host-vp"](v.at(-4))), purposeNode(v, b, subject, fill)];
    case "located":
      return [node("場所を表す副詞", M["place-word"](end))];
    case "situated":
      return [...child(v[3]), node("場所を表す副詞", M["place-word"](end))];
    case "timed":
      return [...child(v[3]), node("時を表す副詞", M["time-word"](end))];
    case "copular-to":
    case "equate-clauses":
      return [nominalTo("主格補語 C・名詞的用法", v[1])];
    case "equate-ing": {
      const owner = tag(subjectNP) === "activity-name" ? Syntax["personal-np"](subjectNP[1]) : null;
      return [nominalIng("主格補語 C", v[1], owner ? conc(owner) : M.generic, owner ? npText(owner, sub) : "一般の人")];
    }
    case "clause-property":
      return [node("主格補語 C・形容詞", M["clause-adjective-form"](v[1]))];
    case "extrapose-s":
      return delayedNodes(end, fill);
    case "extrapose-o": {
      const r = Lexicon["extraposer-verb"](v.at(-3));
      return [
        verb(word("predicator", r, true)),
        np("目的語 O", v.at(-2)),
        ...delayedNodes(end, fill, implicitActor(r, b, subject)),
      ];
    }
    case "unary": {
      if (tag(v[1]) === "favoriteColorV") return [node("主格補語 C", word("unary", v[1]))];
      const head = lexicalVerb("unary", v[1]);
      return head.sense === "phoneSense" ? [head, node("電話の相手", "未指定", [], "implicit")] : [head];
    }
    case "particle-first":
      return [particleHead(v[1]), particle(v[1]), np("目的語 O", v[2])];
    case "transitive":
    case "reflexive":
    case "object-gap": {
      const pair = tag(v[1]) === "phrasal" && v[1][1];
      const head = pair ? particleHead(pair) : lexicalVerb("binary", v[1]);
      const object = k === "object-gap" ? gap("目的語 O")
        : k === "reflexive" ? node("再帰目的語 O", b[2] + " ← " + subject, [], "gap")
        : np(head.sense === "phoneSense" ? "目的語 O・電話の相手" : "目的語 O", v[2]);
      return pair ? [head, object, particle(pair)] : [head, object];
    }
    case "link-adjective":
    case "link-nominal": {
      const head = verb(word("link", v[1]));
      head.linkSense = tag(Lexicon.LinkEntry.sense(Lexicon.linkFrame(v[1])));
      const complement = k === "link-adjective"
        ? node("主格補語 C・形容詞", M["adjective-form"](end), [], "phrase")
        : np("主格補語 C", end);
      complement.children.unshift(node("意味上の主語", subject, [], "implicit"));
      return [head, complement];
    }
    case "copular":
      return [node("主格補語 C・形容詞", M["adjective-form"](v[1]))];
    case "copular-np":
      return [np("主格補語 C", v[1])];
    case "compare-to":
    case "compare-clause": {
      const [, c, adj, y, u] = v, a = M["adjective-form"](adj);
      const standard = u ? ["clause-standard", y, u] : ["nominal-standard", y];
      return [node("比較表現", M["comparison-form"](c)(adj), [
        ...comparisonParts(c, a, M["comparative-form"](adj)),
        standardNode(M["comparison-marker"](c), standard, head(v), () => [node("形容詞", a)]),
      ])];
    }
    case "extent": {
      const adj = Lexicon["scale-adjective"](null)(v[3]);
      return [node("主格補語 C・形容詞句", "", [
        measureNode("程度を表す数量", v[2]), node("形容詞", M["adjective-form"](adj)),
      ], "phrase")];
    }
    case "difference": {
      const adj = Lexicon["scale-adjective"](null)(v[3]);
      const label = tag(v[3]) === "age-scale" ? "年齢差" : "長さの差";
      return [node(label, M["difference-form"](null)(v[2])(v[3]), [
        measureNode("差を表す数量", v[2]), node("比較級", M["comparative-form"](adj)),
        tag(end) === "just" && standardNode("than", end[1], head(v), () => [node("形容詞", M["adjective-form"](adj))]),
      ])];
    }
    case "graded": {
      const [, grade, adj] = v;
      if (tag(grade) === "highest")
        return [node("主格補語 C・最上級", M["grade-form"](grade)(adj),
          [node("冠詞", "the"), node("最上級", M["superlative-form"](adj)), domainNode(grade[1])])];
      return [node(tag(grade) === "increasing" ? "比較級の反復" : "主格補語 C・程度", M["grade-form"](grade)(adj))];
    }
    case "compare-amount": {
      const [, c, h, q, m, n, standard] = v;
      const amount = ["amount-noun", c, q, m, n];
      return [
        verb(M["amount-verb"](t)(b[1])(f)(h)),
        np("目的語 O", amount),
        standardNode(M["quantity-marker"](null)(q), standard, head(v), (y, u) => [
          node("復元した動詞", M["amount-verb"](u)(conc(y)[1])(["bare"])(h), [], "verb"),
          node("数量を比べる名詞句", M["amount-body"](c)(m)(n), [], "noun"),
        ]),
      ];
    }
    case "passive-prep":
      return [
        node("受動・過去分詞", F["prep-stem"](t)(b[1])(f)(v[1]), [], "verb"),
        node("受動で残る前置詞", M["prep-word"](v[1]), [
          node("前置詞の目的語 の空所", "← " + subject, [], "gap"),
        ], "phrase"),
        ...agentNodes(end),
      ];
    case "passive":
    case "passive-by":
      return [
        ...passiveHead(v[1]),
        v[2] && node("動作主", "by", [np("前置詞の目的語", v[2])]),
      ].filter(Boolean);
    case "object-predicate":
    case "object-tough-to": {
      const tough = k === "object-tough-to";
      const [r, x] = v.slice(tough ? 3 : 1);
      const marker = L["predicator-prefix"](r);
      const label = ["findV", "seeAsV"].includes(tag(r)) ? "動詞 V・判断" : "動詞 V";
      return [
        node(label, word("predicator", r, true), [], "verb"),
        np("目的語 O", x),
        ...marker.map((w) => node("判断の標識", w)),
        tough ? toughNode("目的格補語 C", v.slice(-5), npText(x), implicitActor(r, b, subject))
              : node("目的格補語 C・形容詞", M["adjective-form"](end)),
      ];
    }
    case "object-nominal":
      return [
        lexicalVerb("predicator", v[1]),
        np("目的語 O", v[2]),
        np("目的格補語 C", v[3]),
      ];
    case "event-object":
    case "passive-event": {
      const passive = k === "passive-event";
      const r = v.at(passive ? -5 : -4);
      const [x, form, vp] = v.slice(-3);
      const ing = tag(form) === "ongoing";
      const role = ["seeEvent", "hearEvent"].includes(tag(r)) ? "知覚" : "使役";
      const kind = ing ? "現在分詞" : passive ? "to 不定詞" : "原形不定詞";
      return [
        node((passive ? "受動・" : "動詞 V・") + role, word("event", r), [], "verb"),
        ...(passive ? agentNodes(x) : [np("目的語 O", x)]),
        nonfinite((passive ? "受動の補語" : "目的格補語 C") + "・" + kind,
          ing ? ["simple-ing"] : ["simple-aspect"], vp, passive ? b : conc(x),
          passive ? subject : npText(x), { ing, bare: !passive, gapWord: fill, subjectNP: passive ? subjectNP : x }),
      ];
    }
    case "result-object": {
      const [, r, , x, action, agent] = v;
      const role = tag(r) === "haveEvent" ? "使役" : "知覚";
      return [
        node("動詞 V・" + role, word("event", r), [], "verb"),
        np("目的語 O", x),
        node("目的格補語 C・過去分詞", "", [
          node("意味上の主語", npText(x), [], "implicit"),
          ...passiveHead(action),
          ...agentNodes(agent),
        ], "clause"),
      ];
    }
    case "double-object":
      return [verb(word("transfer", v[1], true)), np("間接目的語 O₁", v[2]), np("直接目的語 O₂", v[3])];
    case "to-dative":
      return [
        verb(word("transfer", v[2], true)),
        np("直接目的語", v[3]),
        node("受け手", "to", [np("前置詞の目的語", v[4])]),
      ];
    case "with-prep":
    case "prep-gap":
      if (frontedPP) return [verb(F["prep-stem"](t)(b[1])(f)(v[1])), gap("前置詞句")];
      if (!v[2] || tag(v[1]) === "goToV" || tag(v[1]) === "lookAtV") {
        const label = { lookAtV: "視線の対象・前置詞句", goToV: "行き先" }[tag(v[1])] || "残置した前置詞";
        return [
          verb(F["prep-stem"](t)(b[1])(f)(v[1])),
          node(label, M["prep-word"](v[1]), [v[2] ? np("前置詞の目的語", v[2]) : gap("前置詞の目的語")], "phrase"),
        ];
      }
      return [verb(word("prep", v[1])), v[2] ? np("前置詞の目的語", v[2]) : gap("前置詞の目的語")];
    case "admitted-to":
    case "admitted-to-gap":
      return [verb("admitted to"), v[1] ? np("前置詞の目的語", v[1]) : gap("前置詞の目的語")];
    case "adverb-clause":
      return [comp(v[1]), adverbQuestion("目的語 O・間接疑問文", v[2], v[3], false)];
    case "how-clause":
      return [comp(v[1]), degreeClause("目的語 O・間接疑問文", v[2], v[4], false, false)];
    case "wh-complement":
      return [comp(v[1]), whQuestion("目的語 O・間接疑問文", v[2], v[3], false)];
    case "tell-that": {
      const [y, marker, x, i, vp] = v.slice(-5);
      return [
        verb(word("object-controller", ["tellV"])),
        np("間接目的語 O₁・伝える相手", y),
        embeddedClause("直接目的語 O₂・伝える内容", M["declarative-prefix"](marker).join(""), x, i, vp, fill),
      ];
    }
    case "polar-clause":
    case "declarative-clause": {
      const polar = k === "polar-clause";
      const [verb, marker, x, i, vp] = v.slice(-5);
      const connective = polar ? M["marker-form"](marker) : M["declarative-prefix"](marker).join("");
      return [
        comp(verb),
        embeddedClause(polar ? "目的語 O・間接疑問文" : "目的語 O・平叙の補文",
          connective, x, i, vp, polar ? "" : fill),
      ];
    }
    case "independent-ing":
      return [comp(v[1]), ingClause("目的語 O", v[3], v[4], end, b, subject)];
    case "controlled-ing":
      return [
        comp(v[2]),
        nonfinite("目的語 O・動名詞節", v[3], end, b, subject, { ing: true, gapWord: fill }),
      ];
    case "raise-s-to":
      if (["haveToV", "needToV"].includes(tag(v[3])))
        return [
          node("準助動詞・一般動詞", word("raiser", v[3]), [], "verb"),
          nonfinite("主語を共有する不定詞節", v[4], end, b, subject, { gapWord: fill, subjectNP }),
        ];
      return [
        verb(word("raiser", v[3])),
        nonfinite("主語繰り上げ", v[4], end, b, subject, { gapWord: fill, subjectNP }),
      ];
    case "bare-dare":
      return [
        node("一般動詞・dare", word("complement", ["dareV"], true), [], "verb"),
        nonfinite("原形不定詞", v[2], end, b, subject, { gapWord: fill, bare: true }),
      ];
    case "control-s-to": {
      if (["ableA", "dareV"].includes(tag(v[2])))
        return [
          node(tag(v[2]) === "ableA" ? "形容詞・能力" : "一般動詞・dare", word("complement", v[2], true), [], "verb"),
          nonfinite("主語コントロール", v[3], end, b, subject, { gapWord: fill }),
        ];
      const label =
        tag(Patterns["pattern-of"](null)(null)(v)) === "SVO"
          ? "目的語 O・名詞的用法・主語コントロール"
          : "主語コントロール";
      return [comp(v[2]), nonfinite(label, v[3], end, b, subject, { gapWord: fill })];
    }
    case "raise-o-to":
    case "control-o-to": {
      const raised = k === "raise-o-to",
        x = v.at(-3);
      const complement = nonfinite(raised ? "目的格補語 C・ECM" : "目的語コントロール", v.at(-2),
        end, conc(x), npText(x), { gapWord: fill });
      if (!raised && ["tellV", "requestV"].includes(tag(v.at(-4))))
        complement.reportedDirective = tag(v.at(-2)[1]);
      return [
        verb(word(raised ? "object-raiser" : "object-controller", v.at(-4))),
        np(raised ? "繰り上げ目的語 O" : "目的語 O", x),
        complement,
      ];
    }
    case "ecm-passive-to": {
      const [r, agent, aspect, vp] = v.slice(-4);
      return [
        node("受動・ECM", word("object-raiser", r), [], "verb"),
        ...agentNodes(agent),
        nonfinite("受動の補語・to 不定詞", aspect, vp, b, subject, { gapWord: fill, subjectNP }),
      ];
    }
    case "tough-to":
      return [toughNode("主格補語 C", v.slice(-5), subject)];
    case "degree-adjective":
    case "degree-to": {
      const degree = M["degree-form"](v[1])(v[2]);
      const adj = node("形容詞", M["adjective-form"](v[2]));
      const parts = tag(v[1]) === "tooDeg"
        ? [node("程度副詞・形容詞の前", "too"), adj]
        : [adj, node("程度副詞・形容詞の後", "enough")];
      if (k === "degree-to") {
        const [aspect, vp] = end.slice(-2);
        parts.push(tag(end) === "subject-modifier"
          ? nonfinite("不定詞節・主語を共有", aspect, vp, b, subject, { subjectNP })
          : toPhrase("不定詞節・目的語が空所", end.at(-3), aspect, vp, { gapWord: subject }));
      }
      return [node("主格補語 C・程度構文", degree, parts)];
    }
    case "manner":
      return [...child(v[3]), node("様態副詞", M["adverb-form"](v[4]))];
    case "degree-manner": {
      const [, , vp, adv, degree] = v, base = M["adverb-form"](adv);
      const body = child(vp), higher = M["adverb-higher"](adv);
      if (tag(degree) === "adverb-comparative") return [...body, node("副詞の比較級", higher)];
      if (tag(degree) === "adverb-superlative") return [...body, node("副詞の最上級", M["adverb-highest"](adv))];
      const [, c, standard] = degree;
      return [...body, node("副詞の比較", M["adverb-start"](c)(adv), [
        ...comparisonParts(c, base, higher),
        standardNode(M["comparison-marker"](c), standard, head(vp), (y, u) => [
          ...predicate(vp, conc(y), u, [tag(head(vp)) === "passive-head" ? "participle" : "bare"],
            fill, npText(y, sub), y),
          node("様態副詞", base),
        ]),
      ])];
    }
    case "first-place":
      return [...child(v[3]), node("順序を表す副詞", "first")];
    case "in-class":
      return [...child(v[3]), node("場所", "in this class")];
    case "with-instrument":
      return [...child(v[3]), node("動詞句を修飾・道具", "with", [np("前置詞の目的語", v[4])], "phrase")];
    case "rain":
      return [verb(F["rain-form"](t)(b[1])(f))];
    case "be-a-problem":
      return [node("存在するもの", "a problem")];
    default:
      throw Error(k);
  }
}
// The tree always shows the finite chain in its full form. A choice
// of spelling is local to one analysis, including each reading of 's.
function spellings(a) {
  const words = P.wording(a);
  return {
    original: P.reproduce(a),
    expanded: L.linearize(a[1])(a[2]),
    changes: words.filter((w) => tag(w) === "contraction").map(([, short, full]) => [short, full]),
    possessive: words.some((w) => tag(w) === "plain-word" && /['’]s$/.test(w[1])),
  };
}

function cleftView([, focus, i, d], form) {
  const [t, p, focusCase, marker] = form.slice(-4);
  const c = Syntax["focus-case"](null)(null)(focusCase);
  const fill = npText(focus, c), markerWord = M["cleft-prefix"](null)(null)(marker).join(" ");
  const isSubject = tag(d) === "subject-site";
  const role = isSubject ? "主語" : tag(d[2]) === "prep-object" ? "前置詞の目的語" : "目的語";
  const body = isSubject
    ? [node("主語 S の対応先", "← " + fill, [], "gap"),
       ...finite(null, d[1], i, false, false, fill, false, M["cleft-concord"](c)(focus))]
    : finite(d[4], d[5], i, false, false, fill);
  return node("分裂文・SVC", inflName(Clause["cleft-inflection"](t)(p)), [
    node("分裂文の it", "It", [], "noun"),
    node("動詞句 VP", "", [
      node("動詞 V・be", L["cleft-be"](t)(p)[2].join(" "), [], "verb"),
      np("焦点 C・後続節の" + role, focus, c),
    ], "phrase"),
    node(clauseLabel("焦点に続く節", d.at(-1)), inflName(i), [
      node("分裂文の標識", markerWord || "∅", [], markerWord ? "" : "implicit"), ...body,
    ], "clause"),
  ], "clause");
}

// Keep the concessive marker separate from the wh phrase. Only the
// latter supplies a participant to the subordinate verb.
function everAdjunct(m, e, first) {
  const bare = tag(m) === "no-matter";
  const clause = everBody(m, e, first && !bare);
  if (bare) clause.children.unshift(node("譲歩の標識", cap("no matter", first)));
  return clause;
}

function everBody(m, e, first) {
  if (tag(e) === "nominal-ever") return everNominal("譲歩節", m, e[1], e[2], e[3], first);
  if (tag(e) === "degree-ever") return degreeClause("譲歩節・程度", e[1], e[3], false, first, tag(m) === "no-matter" ? null : m);
  const [, , c, x, i, v] = e;
  const role = { timeAdv: "時", placeAdv: "場所", wayAdv: "様態" }[tag(c)];
  const readings = Syntax["ever-readings"](m)(e);
  const title = readings.some((r) => tag(r) === "by-circumstance") ? "副詞節" : "譲歩節";
  const word = M["circumstance-form"](m)(c).split(" ").at(-1);
  const intro = node("節を導く語句・" + role, cap(word, first));
  const clause = node(clauseLabel(title + "・" + role, v), inflName(i),
    [intro, ...finite(x, v, i, false, false)], "clause");
  clause.everReadings = readings;
  return clause;
}

function everView(entry) {
  const [, [, , x, v, frequency, m, e], form] = entry;
  const [position, i] = form.slice(-3);
  const front = tag(position) === "initial-ever";
  const options = { frequency: frequency[1], position: ["mid-position"], main: entry };
  const main = node(clauseLabel("主節", v), inflName(i),
    finite(x, v, i, false, !front, "", true, null, options), "clause");
  const adjunct = everAdjunct(m, e, front);
  return node(clauseLabel("平叙文", v), "", front ? [adjunct, main] : [main, adjunct], "clause");
}

function commandView([, courtesy, polarity, number, v], reporter = null, audience = "you") {
  const polite = tag(courtesy) === "please", negative = tag(polarity) === "negative";
  const request = polite || tag(reporter) === "report-ask";
  const title = reporter ? (request ? "引用・依頼" : "引用・命令") : (request ? "依頼文" : "命令文");
  const binder = M["pronoun-concord"](Syntax.addressee(number));
  const [subject, ...verbs] = nonfinite(title, ["simple-aspect"], v, binder, audience, { bare: true }).children;
  if (negative) {
    const [aux, not] = L["command-aux"](polarity);
    verbs.unshift(node("命令文の助動詞", cap(aux, !polite), [], "verb"), node("命令文の否定", not));
  } else if (!polite) verbs[0].word = L.capitalize(verbs[0].word);
  const body = node(clauseLabel(title, v), negative ? "否定" : "肯定", [
    polite && node("依頼の表現", L.capitalize(L["courtesy-words"](courtesy)[0])),
    subject, node("動詞句 VP", "", verbs, "phrase"),
  ], "clause");
  body.command = { number: tag(number) === "singular" ? "単数" : "複数", negative };
  return body;
}

function directSpeech([, [, speaker, reporter, q], form]) {
  const [t, style] = form.slice(-2), y = Syntax.listener(reporter)[1];
  const audience = y ? npText(y) : "聞き手（文脈で決まる）";
  const matrix = node("伝達節", inflName(Clause["simple-positive"](t)), [
    np("主語 S・発話者", speaker, sub, true),
    node("伝達動詞 V", L["report-verb"](t)(conc(speaker)[1])(reporter), [], "verb"),
    y && tag(reporter) === "report-say" ? node("前置詞", "to") : null,
    y ? np("聞き手", y) : node("聞き手", "未指定", [], "implicit"),
  ], "clause");
  let body;
  if (tag(q) === "quote-adverb") {
    body = adverbQuestion("引用・直接疑問文", q[1], q[2], true);
  } else if (tag(q) === "quote-query") {
    body = whQuestion("引用・直接疑問文", q[1], q[2], true);
  } else if (tag(q) === "quote-directive") {
    body = commandView(q[1], reporter, audience);
  } else {
    const [x, i, v] = q.slice(-3), polar = tag(q) === "quote-polar";
    body = node(clauseLabel(polar ? "引用・直接疑問文" : "引用・平叙文", v), inflName(i),
      finite(x, v, i, polar, true), "clause");
  }
  const annotate = (part) => {
    part.children.forEach(annotate);
    if (part.pronoun === "iP")
      part.children.push(node("発話者を指す", npText(speaker, sub), [], "implicit"));
    if (["youSgP", "youPlP"].includes(part.pronoun))
      part.children.push(node("聞き手を指す", audience, [], "implicit"));
  };
  annotate(body);
  return node("直接話法", "", [matrix, node("引用の開始", ", " + L.opening(style)), body,
    node("引用の終わり", L["quote-text"](q).at(-1) + L.closing(style))], "clause");
}

function view(entry) {
  const [, tree, form] = entry;
  const k = tag(tree);
  if (k === "imperative") return commandView(tree[1]);
  if (k === "direct-speech") return directSpeech(entry);
  if (k === "with-ever") return everView(entry);
  if (k === "short-exclamation") return degreePhrase(tree[1], "感嘆表現", true);
  if (k === "exclamation") return degreeClause("感嘆文", tree[1], tree[2]);
  if (k === "adverbial-question") return adverbQuestion("直接疑問文", form.at(-1), tree[1], true);
  if (k === "how-question") return degreeClause("直接疑問文", tree[1], tree[3], true);
  if (k === "wh-query") return whQuestion("直接疑問文", form.at(-1), tree[1], true);
  if (k === "clause-relative") {
    const [, , x, v, j, w] = tree, i = form.at(-1);
    const main = node(clauseLabel("主節", v), inflName(i), finite(x, v, i, false, true), "clause");
    const comment = node(clauseLabel("関係節・非制限用法", w), inflName(j), [
      node("関係詞・先行する出来事全体", "which", [], "gap"),
      ...finite(null, w, j, false, false, "which", false, M["pronoun-concord"](["itP"])),
    ], "clause");
    comment.relativeTarget = "出来事全体";
    return node(clauseLabel("平叙文", v), "", [main, comment], "clause");
  }
  if (k === "supplemented") {
    const [, , x, v, clause] = tree;
    const [placement, i] = form.slice(-2);
    const front = tag(placement) === "before-main";
    const main = node(clauseLabel("主節", v), inflName(i), finite(x, v, i, false, !front), "clause");
    const part = supplement(clause, x, front);
    return node(clauseLabel("平叙文", v), "", front ? [part, main] : [main, part], "clause");
  }
  if (k === "correlative")
    return node("相関比較", "", [scaleView(tree[1], true), scaleView(tree[2], false)], "clause");
  if (k === "cleft") return cleftView(tree, form);
  if (k === "frequent") {
    const [, , frequency, x, v] = tree, [position, i] = form.slice(-3);
    const label = tag(position) === "initial-position" ? "倒置した平叙文" : "平叙文";
    return node(clauseLabel(label, v), inflName(i),
      finite(x, v, i, false, true, "", true, null, { frequency, position, main: entry }), "clause");
  }
  if (k === "simple") {
    if (tag(form) === "initial-purpose") {
      const [, , x, v] = tree, i = form.at(-1), host = Syntax["host-vp"](v.at(-4));
      const purpose = purposeNode(v, conc(x), npText(x, sub), "", true);
      const main = node(clauseLabel("主節", host), inflName(i), finite(x, host, i, false, false), "clause");
      return node(clauseLabel("平叙文", host), "", [purpose, main], "clause");
    }
    if (tag(form) === "emphatic") {
      const i = Clause["simple-positive"](form.at(-2));
      return node(clauseLabel("強調の平叙文", tree[3]), inflName(i),
        finite(tree[2], tree[3], i, false, true, "", true, null, { emphatic: true }), "clause");
    }
    const i = form[3].at(-1),
      q = tag(form[2]) === "interrogative";
    return node(
      clauseLabel(q ? "疑問文" : "平叙文", tree[3]),
      inflName(i),
      finite(tree[2], tree[3], i, q, true),
      "clause",
    );
  }
  const [, , , x, v, c, y, j, w] = tree,
    shared = tag(form) === "share-subject",
    elided = tag(form) === "elide-vp";
  const marked = tag(form) === "were-if",
    front = marked ? tag(form.at(-4)) === "before-main" : tag(form) === "fronted",
    coord = tag(c) === "coordinate",
    i = shared || elided ? j : marked ? form.at(-3) : form.at(-1);
  const readings = Conditionals["conditional-readings"](entry);
  const conditional = readings.length > 0;
  const a = node(
    clauseLabel(coord ? "第1節" : conditional ? "帰結節" : "主節", v),
    inflName(i),
    finite(x, v, i, false, !front, "", true, null, { main: entry }),
    "clause",
  );
  const link = node("接続詞", cap(M["connector-form"](c), front));
  const other = finite(y, w, j, false, false, "", true, null, { were: marked });
  if (shared) other[0] = node("共有する主語", npText(y, sub), [], "implicit");
  if (elided)
    other.splice(
      1,
      1,
      node("VP 省略", L["ellipsis-text"](null)(conc(y)[1])(j)(v), [
        node("復元した動詞句", "", other[1].children, "implicit"),
      ]),
    );
  const conditionForm = conditional ? conditionName(j, marked) : inflName(j);
  const role = coord ? "第2節" : conditional ? "条件節" : Lexicon["purpose-connector"](c) ? "目的の副詞節" : "従属節";
  const z = node(clauseLabel(role, w), conditionForm, other, "clause");
  const result = node(coord ? "等位接続" : conditional ? "条件文" : "複文", "", front ? [link, z, a] : [a, link, z], "clause");
  if (conditional) result.conditions = readings.map(([kind, from, to]) =>
    kind === "imagined" ? { kind, condition: tag(from), consequence: tag(to) } : { kind });
  return result;
}

// Explain one path through the grammar. A longer prefix is not evidence
// that another analysis, or another variety of English, is impossible.
function explain([, consumed, remaining, expectation]) {
  const [kind, detail] = expectation;
  switch (kind) {
    case "excluded-state":
      return "この文法では " + M["adjective-form"](detail) +
        " を動作時の主語の状態を表す二次述語に使えません。動作の仕方を表すなら副詞を試してください。";
    case "unassessed-state":
      return M["adjective-form"](detail) +
        " は登録済みですが、動作時の主語の状態を表す二次述語として使えるかは未判断です。";
    case "relative-comma":
      return "文の途中に補足の関係節を挟むときは、John, who lives here, is a teacher. のようにコンマで囲みます。";
    case "aside-marker":
      return "補足の関係節なら " + M["supplement-marker"](detail) +
        " などを使います。非制限用法では that に替えたり関係詞を省いたりできません。";
    case "whom-subject":
      return "whom は目的格です。節の主語を尋ねるときや主格の関係詞には who を使います。";
    case "amount-head":
      return tag(detail) === "count"
        ? "この文法では how many の後に books や old books のような可算名詞の複数形が必要です。水の量なら how much water です。"
        : "この文法では how much の後に water のような不可算名詞が必要です。本の冊数なら how many books です。値段を尋ねる how much は未対応です。";
    case "amount-order":
      return (tag(detail) === "count" ? "疑問句全体が主語なら複数扱いです。" : "疑問句全体が主語なら単数扱いです。") +
        "目的語を尋ねる直接疑問文では、疑問句の後に助動詞、主語の順で続けます。";
    case "whose-head":
      return "この文法では whose book や whose old books のように、whose の後ろに可算名詞を含む句が必要です。";
    case "prep-question-np":
      return "前置詞の後ろに疑問句が必要です。この文法では人を直接尋ねるときは to whom のように目的格を使います。";
    case "repeated-prep":
      return "前置詞はすでに疑問句と一緒に前に出ています。動詞の後ろで同じ前置詞を繰り返さないでください。";
    case "pp-order":
      return "前置詞句で始まる直接疑問文では、助動詞を主語の前に置きます。例は To whom did Mary talk? です。";
    case "particle-order":
      return "この句動詞では、人称代名詞や再帰代名詞を動詞と " + M["particle-word"](detail) + " の間に置きます。";
    case "fronted-particle":
      return "この動詞と組になる " + M["particle-word"](detail) +
        " は不変化詞です。疑問詞や関係詞と一緒に前に出さず、動詞の後ろに残します。";
    case "particle-required":
      return "この語義では目的語の後に不変化詞が必要です。pick it up や turn it off の語順を確認してください。";
    case "prep-position":
      return "前置詞 " + M["prep-word"](detail) + " を目的語の前に置きます。look at it と pick it up の語順を比べてみましょう。";
    case "prep-selection":
      return "前に出した " + M["prep-word"](detail) + " と組み合わさる動詞を確認してください。助動詞が要求する動詞の形にも注意しましょう。";
    case "pp-marker":
      return "前置した前置詞の後ろには " + M["prep-relative"](detail) +
        " を置きます。この位置では that も省略も使えません。";
    case "apposition-comma":
      return "文の途中で同格の補足が終わる位置にコンマを置きます。John, my brother, lives here. のように補足を囲みます。";
    case "content-that":
      return "この名詞に続く節に空所がありません。内容を表すなら、この文法では the news that Mary arrived のように that を置きます。";
    case "measure-number":
      return tag(expectation[2]) === "singular"
        ? "one の後ろには単数形の単位を置きます。例は one hour です。"
        : "この数詞には複数形の単位を続けます。例は three hours や ten meters です。";
    case "measure-unit":
      return {
        temporal: "ここでは時間の単位を探しました。three hours や two days のように書きます。",
        spatial: "ここでは長さの単位を探しました。three miles や ten meters のように書きます。",
        monetary: "この cost の用法では、金額を one dollar や ten dollars のように書きます。",
      }[tag(detail)];
    case "measure-adjective":
      return tag(detail) === "temporal"
        ? "時間の単位の後ろには、ten years old や two years older のように年齢を表す形容詞を置けます。"
        : "長さの単位の後ろには wide や tall、その比較級 wider や taller を置けます。";
    case "price-required":
      return "この用法の cost は金額を要求します。The book costs ten dollars. のように書きます。";
    case "every-interval":
      return "頻度を表す every の後ろには hour、day、year のような単数形の時間の単位を置きます。";
    case "imperative-base":
      return "命令文では動詞の原形を使います。Please や do not（don't）の後ろも同じです。例えば Don't leave. や Don't be late! と書けます。";
    case "command-number":
      return "引用の聞き手の数を確認してください。再帰代名詞は聞き手が一人なら yourself、複数なら yourselves です。";
    case "quote-boundary":
      return 'この文法の直接話法では Mary said, "I am happy." のように伝達節の後にコンマと空白を置き、引用を二重引用符で囲みます。';
    case "quote-capital":
      return "この文法では、引用符の中の文も大文字で始めます。";
    case "quote-endmark":
      return "引用の文末記号を確認してください。平叙文には .、疑問文には ?、命令文には . か ! を閉じ引用符の前に置きます。";
    case "quote-close":
      return '文末記号の直後に、開始に使った引用符と対になる " または ” を置いてください。';
    case "quote-kind":
      return "この文法では質問の引用には ask または say を使い、平叙文の引用には say または tell ＋ 人を使います。";
    case "final-punctuation":
      return "平叙文にはピリオド、疑問文には疑問符を付けます。命令文と What / How で始まる感嘆文には感嘆符も使えます。";
    case "ever-site":
      return "whoever comes / whatever she recommends のように、節内の主語か目的語を複合関係詞が受け持ちます。疑問文のような倒置はしません。";
    case "ever-comma":
      return "文頭の副詞節の後にはコンマと主節を続けます。Whatever happens, I will stay. のように書きます。";
    case "ever-noun":
      return "この文法では whichever book や whichever old books のように、冠詞なしで可算名詞を続けます。";
    case "no-matter-np":
      return "no matter は譲歩節を導きます。名詞句が必要な位置なら、例えば whatever she recommends 全体を目的語にできます。";
    case "exclamation-start":
      return "この文法で感嘆符を使えるのは命令文と、What または How で始まる感嘆表現です。";
    case "what-degree":
      return "What a good book! のように単数の可算名詞には a / an が必要です。複数形や不可算名詞なら What beautiful flowers! や What good news! のように冠詞を付けません。";
    case "how-degree":
      return "how の直後に形容詞か副詞を置きます。単数の可算名詞を続ける場合は how difficult a problem の語順です。";
    case "degree-order":
      return tag(detail) === "interrogative"
        ? "直接疑問文では How difficult is it? のように be や助動詞を主語の前に出します。"
        : "ここでは感嘆文と間接疑問文は how difficult it is のように主語を動詞の前に置きます。句だけで感嘆を表すときは末尾に ! を付けます。";
    case "initial-capital":
      return "文頭の文字を大文字にしてください。";
    case "single-space":
      return "単語の間の半角スペースは1つにしてください。";
    case "conjunct-case":
      return tag(detail) === "nominative"
        ? "この文法では、主語の名詞句を and で結ぶときは両方とも主格にします。John and I のように、片方だけを主語にした形で確認できます。"
        : "動詞や前置詞の目的語を and で結ぶときは、John and me のように代名詞を目的格にします。and の後に新しい主語を置くなら、動詞も続けます。";
    case "conjunct-np":
      return "名詞句を結ぶ読みでは、and の後にもう一つ名詞句が必要です。";
    case "subject-np":
      return "ここから主語になる名詞句を探しました。人称代名詞なら主格を使います。";
    case "object-np":
      return "ここから名詞句を探しました。人称代名詞なら目的格を使います。";
    case "quantity-number-error":
      return "数を比べるなら fewer books / as many books、量を比べるなら less water / as much water を使います。more の後ろも複数名詞か不可算名詞です。";
    case "rank-number":
      return "one of the oldest books のように、集合を表す名詞は複数形です。主語にしたとき、句全体は one に合わせて単数として扱います。";
    case "comparison-degree":
      return "older / fastest のように語形が変化する語には more / most を重ねません。as ... as の間では原級を使います。";
    case "comparison-aux":
      return tag(detail) === "lexical"
        ? "比較節の動詞を省略するときは、主語と時制に合う do / does / did を残します。Mary does と they do を比べてみましょう。"
        : "この比較節では主語と時制に合う be を残します。than she is や than they were の形です。";
    case "comparison-case":
      return "比較対象が名詞句だけなら than her、比較節の主語なら than she does のように主格を使います。";
    case "comparison-than":
      return "比較級に比較対象を続けるときは older than Mary のように than を置きます。";
    case "comparison-as":
      return "同等比較で基準を続ける場合は as old as Mary のように原級の後ろにも as を置きます。";
    case "paired-comparison":
      return "相関比較は The more I read, the more I learn. のようにコンマで区切り、両方の節を the と比較級で始めます。";
    case "negative-inversion":
      return "否定の副詞句で文を始めたら、助動詞か be を主語の前に置いて倒置します。一般動詞の単純形なら do / does / did を使います。";
    case "emphatic-verb":
      return "強調の do / does / did の後ろには一般動詞の原形を置きます。時制と主語との一致は do の形で示します。";
    case "cleft-subject-marker":
      if (consumed.at(-1) === "whom")
        return "whom は目的語に対応するので、後ろに節の主語が必要です。人を表す焦点が主語になる場合は who か that を使います。";
      return "分裂文で焦点が後ろの節の主語になる場合は that か、人なら who を置きます。主語を表す標識は省略できません。";
    case "cleft-person":
      return "分裂文で who / whom は人を表す焦点に使います。物を表す焦点には that を使います。";
    case "enough-position":
      return "形容詞の程度なら old enough のように後ろへ置きます。数量なら enough books や enough water のように複数名詞・不可算名詞の前です。";
    case "such-article":
      return "単数の可算名詞なら such a good book のように such の後に a / an を置きます。複数形や不可算名詞なら such good books や such good news になります。";
    case "degree-article":
      return "この名詞句では so good a book や too difficult a problem の順です。形容詞の後に a / an と単数の可算名詞を置きます。";
    case "standard-as":
      return "as ＋ 形容詞 ＋ a / an ＋ 名詞に続けて、もう一つの as で比較対象を示します。";
    case "standard-than":
      return "no less a scientist のような表現の後で、than を使って比較対象を示します。";
    case "noun-tail":
      return "名詞句が完成していません。限定詞と名詞の単複や、a と an の使い分けを確認してください。";
    case "link-complement":
      if (tag(detail) === "lookV")
        return "見え方を表すときは look happy のように形容詞を続けます。視線の対象を示すときは look at John のように at を使います。";
      return "become の後には、変化した後の状態や身分を表す形容詞や名詞句が必要です。例は become happy や become a teacher です。";
    case "be-complement":
      return "be の後に続く補語を探しました。形容詞や名詞句などを続けられます。";
    case "inverted-agreement":
    case "adverb-agreement":
    case "negative-agreement":
    case "finite-verb": {
      const person = { first: "一", second: "二", third: "三" }[tag(detail[1])];
      const number = tag(detail[2]) === "plural" ? "複数" : "単数";
      if (kind === "adverb-agreement" || kind === "inverted-agreement")
        return "主語は" + person + "人称" + number + "です。主語の前に置いた助動詞や be の形を確認してください。";
      if (kind === "negative-agreement")
        return "主語は" + person + "人称" + number + "です。主語の前の否定短縮形が人称と数に合うか確認してください。";
      const tense = ["was", "were"].includes(remaining[0]) ? "past" : "present";
      const be = M["be-form"]([tense])(detail)(["finite"]);
      const example = ["is", "are", "am", "was", "were"].includes(remaining[0])
        ? " この時制の be 動詞なら " + be + " です。"
        : "";
      return (
        "主語は" + person + "人称" + number + "です。主語と時制に合う動詞の形を確認してください。" + example
      );
    }
    case "selected-verb": {
      const form = { bare: "原形", participle: "過去分詞", ing: "ing 形" }[tag(detail)];
      return "この位置で動詞の" + form + "を探しました。直前の語と組み合わせられる形を確認してください。";
    }
    case "required-object":
      return "動詞または前置詞の目的語が必要です。人称代名詞なら目的格を使います。";
    case "required-gap":
      return "この読みでは動詞や前置詞の目的語に空所が必要です。すでに目的語を置いていないか確認してください。";
    case "remote-consequent":
      return "この断片では、仮定法の were に対応する帰結節で would / could / might / should を使います。過去の帰結なら、その後に have ＋ 過去分詞を続けます。";
    case "conditional-comma":
      return "文頭の従属節と主節の間にコンマと空白を置きます。";
    case "contracted-d":
      return "’d が had なら過去分詞、would なら動詞の原形を続けます。would have の後ろは過去分詞です。";
    case "negative-to":
      return "不定詞を否定するなら not to ＋ 原形です。try の後ろには not ＋ 動名詞を置くこともできます。";
    case "purpose-link":
      return tag(detail) === "inOrder"
        ? "目的の不定詞なら in order to または in order not to、主語を置く節なら in order that を使います。"
        : "目的の不定詞なら so as to または so as not to を使います。主語を置く節なら so that で始めます。";
    case "finite-purpose-subject":
      return "so that や in order that の後ろには主語と動詞を置きます。主節と主語を共有する不定詞なら in order to などを使います。";
    case "purpose-main":
      return "文頭の目的句と結び付く主節を確認してください。この断片では移動・電話・読書を表す一部の動詞に対応しています。";
    case "infinitive-to":
      return "この読みでは to に続く不定詞が必要です。";
    case "event-start":
      return Lexicon.eventFrame(detail)[2]
        ? "この読みでは目的語の後に原形不定詞か分詞を置きます。原形の前に to は付きません。"
        : "使役の読みでは目的語の後に動詞の原形を置きます。to は付きません。";
    case "passive-start":
      return Lexicon.eventFrame(detail)[2]
        ? "知覚動詞の受動形では、動詞の原形の前に to が必要です。進行中の動作なら現在分詞を置けます。"
        : "使役の make を受動形にすると、動詞の原形の前に to が必要です。";
    case "missing-as":
      return "「〜とみなす」という読みの see では、目的語と形容詞の間に as を置きます。";
    case "unexpected-as":
      return "この読みの find では目的語の直後に形容詞を置きます。as は付きません。";
    case "ecm-case":
      return "to 不定詞の意味上の主語を目的格で置きます。例えば he なら him を使います。";
    case "finite-case":
      return "that に続く定形節の主語には主格を使います。例えば him なら he を使います。";
    case "to-or-for":
      return "この読みでは形容詞の後に to ＋ 動詞の原形が続きます。不定詞の主語を明示するときは to の前に for ＋ 名詞句を置きます。";
    case "infinitival-evaluation":
      return "この読みの " + M["clause-adjective-form"](detail) +
        " は不定詞節を取ります。to ＋ 原形、または for ＋ 目的格の名詞句 ＋ to ＋ 原形を試してください。";
    case "gerund-start":
      return "ここでは動名詞を使います。動作をする人を明示する場合は his reading や him reading のように置きます。";
    case "participle-start":
      return "この読みでは分詞節が続きます。reading や having read、受動の examined などの形を確認してください。";
    case "adverb-order":
      return "直接疑問文では疑問句の後に助動詞や be を置き、その後に主語が続きます。Where does John live? の語順を確認してください。";
    case "adverb-conflict":
      switch (tag(detail)) {
        case "howFarQ": return "How far は移動距離を尋ねます。この文法では walk / run / come / go が対象です。距離を表す数量句は重ねません。期間を尋ねる場合は How long を使います。";
        case "howLongQ": return "How long で期間を尋ねているので、答えに当たる three hours などの期間は残しません。";
        case "whereQ": return "Where で場所を尋ねているので、この読みでは here や there を同じ位置に重ねられません。";
        case "whenQ": return "When で時を尋ねているので、この読みでは now や then を同じ位置に重ねられません。";
        default: return "この文法では疑問句と動詞句の組み合わせに対応していません。";
      }
    case "embedded-order":
      return "間接疑問文では whether / if や疑問句の後を平叙文の語順にします。疑問句が主語なら、続けて動詞を置きます。";
    case "clause-end":
      return "ここまでで節が完成しました。後ろに残った語を結び付けられませんでした。";
    case "relative-marker":
      return tag(detail) === "personal"
        ? "人を表す先行詞に対して、この文法では who または that を使います。"
        : "この先行詞に対して、この文法では which または that を使います。";
    default:
      throw Error("Unknown expectation " + kind);
  }
}

export default { P, L, view, mainPattern, explain, spellings, phrases };
