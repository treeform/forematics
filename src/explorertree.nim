## A compact overview for the whole tree and one lazy script per section.
## Both work directly from disk. Statement and section IDs match the HTML files.
import std/[algorithm, htmlparser, json, os, sets, strutils, tables, xmltree]
import explorerformat, explorermodel

const
  treeHtml = staticRead("tree.html")
  treeCss = staticRead("tree.css")
  treeJs = staticRead("tree.js")

proc treeHome*(contents: string): string =
  ## Use the same illustration on the landing page and in the standalone viewer.
  ## Keep the catalogue in the document so old section fragments still work.
  const browse = """
<a id="browse" href="#main">Proof Explorer
  <svg viewBox="0 0 20 20" aria-hidden="true"><path d="M10 2v15m-6-6 6 6 6-6"/></svg>
</a>"""
  result = treeHtml
    .replace("<!-- catalogue styles -->", """<link rel="stylesheet" href="explorer.css">""")
    .replace("index.html#main", "#main")
    .replace("<!-- browse -->", browse)
    .replace("<!-- catalogue -->", """<main id="main" class="contents">""" & contents & "</main>")

type TreeIndex* = object
  sections, axioms: JsonNode
  labels: seq[string]
  kinds: string
  uses, sectionOf, aiProofs: seq[int]
  # Retain formulas and references only for the section being written.
  statements: JsonNode
  sources: CountTable[int]

proc initTree*(): TreeIndex =
  TreeIndex(sections: newJArray(), axioms: newJObject(), statements: newJArray())

proc finishSection(tree: var TreeIndex, outDir: string, section: Section) =
  var sources: seq[array[2, int]]
  for first, count in tree.sources:
    sources.add [first, count]
  # Show the six strongest incoming branches, breaking ties by database order.
  sources.sort(proc(a, b: array[2, int]): int =
    result = cmp(b[1], a[1])
    if result == 0: result = cmp(a[0], b[0]))
  sources.setLen(min(sources.len, 6))
  tree.sections.add %*{
    "first": section.first, "part": section.part.title, "chapter": section.chapter.title,
    "number": section.heading.number, "title": section.heading.title, "sources": sources}
  writeFile(outDir / ("tree-" & $section.first & ".js"),
    "treeSection(" & $section.first & ", " & $tree.statements & ");\n")
  tree.sources.clear()
  tree.statements = newJArray()

proc addStatement*(tree: var TreeIndex, outDir: string, a: Assertion,
                   steps: seq[ProofStep], ctx: FormatContext, section: Section) =
  tree.labels.add a.label
  tree.kinds.add a.kind[0]
  tree.uses.add 0
  tree.sectionOf.add section.first
  # The fork marks new submissions explicitly, sometimes across a line break.
  # Older proofs crediting AI assistance do not carry this marker.
  if a.kind == "Theorem" and "AI generated:" in a.comment.splitWhitespace().join(" "):
    tree.aiProofs.add a.number
  let math = inference(ctx, a)
  if a.kind == "Axiom":
    let markup = synopsis(ctx, a.comment)
    let plain = if markup.len == 0: "" else: parseHtml(markup).innerText.strip()
    tree.axioms[$a.number] = %[math, plain]

  # Count a citation once per proof, even when the same rule is applied
  # repeatedly. Hypotheses have no assertion number or page of their own.
  var seen: HashSet[int]
  var references: seq[int]
  for step in steps:
    let id = ctx.labels.getOrDefault(step.label)
    if id == 0 or seen.containsOrIncl(id): continue
    references.add id
    inc tree.uses[id - 1]
    let source = tree.sectionOf[id - 1]
    if source != section.first: tree.sources.inc(source)
  tree.statements.add %*[math, references]
  if a.number == section.last: tree.finishSection(outDir, section)

proc writeTree*(tree: TreeIndex, outDir: string) =
  let data = %*{"sections": tree.sections, "labels": tree.labels,
    "kinds": tree.kinds, "uses": tree.uses, "axioms": tree.axioms,
    "aiProofs": tree.aiProofs}
  writeFile(outDir / "tree-index.js", "const treeData = " & $data & ";\n")
  writeFile(outDir / "tree.html", treeHtml)
  writeFile(outDir / "tree.css", treeCss)
  writeFile(outDir / "tree.js", treeJs)
