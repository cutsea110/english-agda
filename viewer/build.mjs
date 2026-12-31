// Package Agda 2.9's static, default-only ES modules in dependency order.
// A single inline script works with file:// without running a web server.
import { readFileSync, writeFileSync } from "node:fs";

const modules = new Map();
const read = (url) => readFileSync(url, "utf8");

function bundle(url) {
  if (modules.has(url.href)) return modules.get(url.href).name;
  const body = read(url)
    .replace(
      /^import (\w+) +from "(.+)";$/gm,
      (_, binding, path) => `const ${binding} = ${bundle(new URL(path, url))};`,
    )
    .replace("export default ", "return ");
  const name = `module${modules.size}`;
  modules.set(url.href, { name, body });
  return name;
}

const view = bundle(new URL("view.mjs", import.meta.url));
const chapters = bundle(new URL("examples.mjs", import.meta.url));
const script =
  [...modules.values()].map(({ name, body }) => `const ${name} = (() => {\n${body}\n})();`).join("\n") +
  `\nconst { P, L, view, mainPattern, explain, spellings, phrases } = ${view};\nconst chapters = ${chapters};`;
const html = read(new URL("template.html", import.meta.url)).replace("/*Bundle*/", () =>
  script.replaceAll("</script>", "<\\/script>"),
);
writeFileSync(new URL("../_build/tree-demo.html", import.meta.url), html);
