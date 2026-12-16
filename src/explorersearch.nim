## The local search index loads as a script so it also works over file://.
import std/[htmlparser, json, os, strutils, xmltree]
import explorerformat, explorerlayout, explorermodel

const searchJs = staticRead("explorersearch.js")

proc writeSearch*(outDir: string, entries: seq[Assertion], ctx: FormatContext) =
  let file = open(outDir / "search-index.js", fmWrite)
  try:
    file.write("const statementIndex = [\n")
    for i, entry in entries:
      if i > 0:
        file.write(",\n")
      let markup = description(ctx, entry.comment).replace("</p>", "</p> ")
      let searchable = if markup.len == 0: "" else: parseHtml(markup).innerText.strip()
      file.write($(%[entry.label, entry.kind, searchable]))
    file.write("\n];\n")
  finally:
    file.close()
  writeFile(outDir / "search.js", searchJs)
  let body = """
<h1>Search</h1>
<p class="search-contents"><a href="index.html#main">Contents</a></p>
<form class="search-form label-search" action="search.html" role="search">
  <label for="query">Find a statement by label or description</label>
  <input type="search" id="query" name="q" placeholder="e.g. ax-mp or modus ponens" autocomplete="off">
  <button type="submit">Search</button>
</form>
<noscript><p>Enable JavaScript to search, or <a href="index.html#main">browse the sections</a>.</p></noscript>
<p class="search-status" role="status"></p>
<ol class="search-results"></ol>
<button type="button" id="more-results" hidden>Show more results</button>
<script src="search-index.js" defer></script>
<script src="search.js" defer></script>"""
  writeFile(outDir / "search.html", wrapPage("Search", "search", body))
