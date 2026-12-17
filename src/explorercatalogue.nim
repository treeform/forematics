## The contents and section documents of the static proof explorer.
import std/[os, strutils]
import explorerformat, explorerguide, explorerlayout, explorermodel, explorertree

proc displayNumber(n: int): string = insertSep($n, ',')

proc quantity(count: int, noun: string): string =
  displayNumber(count) & " " & noun & (if count == 1: "" else: "s")

proc sectionStats(section: Section): string =
  result = quantity(section.theorems, "theorem")
  if section.first == section.last:
    result.add " · statement " & displayNumber(section.first)
  else:
    result.add " · statements " & displayNumber(section.first) & "–" & displayNumber(section.last)

proc partTitle(title: string): string =
  # Preserve mathematical names in the database's all-caps part headings.
  result = title
  if result == result.toUpperAscii:
    result = result.toLowerAscii.capitalizeAscii
    for name in ["ZFC", "ZF", "TG", "Zermelo", "Fraenkel", "Tarski", "Grothendieck", "Hilbert"]:
      result = result.replaceWord(name.toLowerAscii, name)
      result = result.replaceWord(name.toLowerAscii.capitalizeAscii, name)

const searchForm = """
<form class="label-search" role="search" method="get" action="search.html">
  <label for="catalogue-query" class="sr-only">Search statements</label>
  <input id="catalogue-query" type="search" name="q" placeholder="Label or description" required>
  <button type="submit">Search</button>
</form>"""

const introduction = """
<p>Forematics is a mathematical playground written in Nim. We share
<a href="https://us.metamath.org/">Metamath</a>’s
ambition to build mathematics from axioms, starting with the rules of logic
and working toward theorems about numbers, sets, and spaces.</p>
<p>This fork starts with <code>set.mm</code>, a library of proofs written by the
Metamath community. It includes additional proofs from
<a href="https://github.com/treeform/forematics/blob/master/mm/SOURCES.md">Metamath contributors</a>
and proofs written by AI agents for Forematics. The Nim verifier checks each step. Once a
theorem has been proved, later proofs can use it as a single step.</p>
<p class="attribution">Metamath’s <code>set.mm</code> is in the
<a href="https://creativecommons.org/publicdomain/zero/1.0/">public domain (CC0)</a>.
Forematics uses the <a href="https://github.com/treeform/forematics/blob/master/LICENSE">MIT License</a>.</p>
"""

proc displayHeading(heading: Heading): string =
  var displayed = heading
  if heading.level == 1: displayed.title = partTitle(heading.title)
  numberedTitle(displayed)

proc tocLink(section: Section): string =
  "<a href=\"" & sectionFile(section) & "\">" &
    explorerformat.escape(displayHeading(section.heading)) & "</a> " &
    "<span class=\"chapter-stats\">" & sectionStats(section) & "</span>"

proc contentsPage(entries: seq[Assertion], ctx: FormatContext, sections: seq[Section]): string =
  var proofs = 0
  for section in sections: proofs += section.theorems
  result = "<h1>Proof Explorer</h1><p class=\"counts\">" &
    quantity(entries.len, "statement") & " · " & quantity(proofs, "theorem") & " · " &
    quantity(sections.len, "section") &
    """ · <a href="tree.html">The Tree of Mathematics</a></p>""" &
    introduction & searchForm & readingGuide(entries, ctx) & "<h2 id=\"contents\">Contents</h2>"
  var listOpen = false
  for i, section in sections:
    let
      newPart = i == 0 or section.part != sections[i - 1].part
      newChapter = newPart or section.chapter != sections[i - 1].chapter
      anchor = " id=\"section" & $section.first & "\""
      linksPart = newPart and section.part.title.len > 0 and section.heading.level == 1
      linksChapter = newChapter and section.chapter.title.len > 0 and section.heading.level == 2
    if newChapter and listOpen:
      result.add "</ol>"
      listOpen = false
    if newPart:
      if i > 0: result.add "</section>"
      result.add "<section class=\"part\">"
      if section.part.title.len > 0:
        if linksPart:
          result.add "<h3" & anchor & ">" & tocLink(section) & "</h3>"
        else:
          result.add "<h3>" & explorerformat.escape(displayHeading(section.part)) & "</h3>"
    if newChapter and section.chapter.title.len > 0:
      if linksChapter:
        result.add "<h4" & anchor & ">" & tocLink(section) & "</h4>"
      else:
        result.add "<h4>" & explorerformat.escape(displayHeading(section.chapter)) & "</h4>"
    if not (linksPart or linksChapter):
      if not listOpen:
        result.add "<ol class=\"chapter-list\">"
        listOpen = true
      result.add "<li" & anchor & ">" & tocLink(section) & "</li>"
  if listOpen: result.add "</ol>"
  if sections.len > 0: result.add "</section>"

proc statementEntry(a: Assertion, ctx: FormatContext): string =
  result = "<article class=\"statement\" id=\"mm" & $a.number & "\">" &
    "<h3 class=\"statement-title\"><a href=\"" & statementFile(a.number) &
    "\">" & explorerformat.escape(a.label) & "</a> <span class=\"statement-info\">" &
    explorerformat.escape(a.kind) & " " & displayNumber(a.number) & "</span></h3>"
  let summary = synopsis(ctx, a.comment)
  if summary.len > 0: result.add "<p class=\"description\">" & summary & "</p>"
  result.add "<div class=\"math inference\">" & inference(ctx, a) & "</div></article>"

proc sectionNav(sections: seq[Section], i: int): string =
  result = "<nav class=\"chapter-nav\" aria-label=\"Section navigation\"><a href=\"index.html#section" &
    $sections[i].first & "\">Contents</a>"
  if i > 0:
    result.add " · <a rel=\"prev\" href=\"" & sectionFile(sections[i - 1]) &
      "\">Previous section</a>"
  if i + 1 < sections.len:
    result.add " · <a rel=\"next\" href=\"" & sectionFile(sections[i + 1]) &
      "\">Next section</a>"
  result.add "</nav>"

proc sectionPage(entries: seq[Assertion], sections: seq[Section], i: int,
                 ctx: FormatContext): string =
  let section = sections[i]
  let nav = sectionNav(sections, i)
  result = nav & "<h1 id=\"mm" & $section.first & "s\">" &
    explorerformat.escape(displayHeading(section.heading)) & "</h1><p class=\"counts\">" &
    sectionStats(section) & "</p>"
  for parent in entries[section.first - 1].headings:
    if parent.level < section.heading.level and parent.comment.len > 0:
      result.add "<details class=\"chapter-sections\"><summary>" &
        explorerformat.escape(displayHeading(parent)) & " — introduction</summary>" &
        "<div class=\"chapter-introduction\">" & description(ctx, parent.comment) &
        "</div></details>"
  if section.heading.comment.len > 0:
    result.add "<div class=\"section-introduction\">" & description(ctx, section.heading.comment) & "</div>"
  for n in section.first..section.last:
    let a = entries[n - 1]
    if n != section.first: result.add "<div id=\"mm" & $n & "s\">"
    for heading in a.headings:
      if heading.level == 4:
        result.add "<h2 class=\"division-heading\">" & explorerformat.escape(displayHeading(heading)) & "</h2>"
        if heading.comment.len > 0:
          result.add "<div class=\"section-introduction\">" & description(ctx, heading.comment) & "</div>"
    result.add statementEntry(a, ctx)
    if n != section.first: result.add "</div>"
  result.add nav

proc writeCatalogue*(outDir: string, entries: seq[Assertion], ctx: FormatContext,
                     sections: seq[Section]) =
  writeFile(outDir / "index.html", treeHome(contentsPage(entries, ctx, sections)))
  for i, section in sections:
    writeFile(outDir / sectionFile(section), wrapPage(displayHeading(section.heading), "catalogue",
      sectionPage(entries, sections, i, ctx)))
