## Older editions grouped the catalogue into chapterN.html documents.
import std/os
import explorerformat, explorerlayout, explorermodel

const routeFragment = """
<script>
  const match = /^#mm([1-9]\d*)s?$/.exec(location.hash);
  if (match) {
    const number = Number(match[1]);
    for (const link of document.querySelectorAll("a[data-first]")) {
      if (number >= Number(link.dataset.first) && number <= Number(link.dataset.last)) {
        location.replace(link.href + location.hash);
        break;
      }
    }
  }
</script>"""

proc writeChapterLinks*(outDir: string, sections: seq[Section]) =
  var start = 0
  while start < sections.len:
    let first = sections[start]
    var stop = start + 1
    while stop < sections.len and sections[stop].part == first.part and
        sections[stop].chapter == first.chapter:
      inc stop

    let title =
      if first.chapter.title.len > 0: numberedTitle(first.chapter)
      elif first.part.title.len > 0: numberedTitle(first.part)
      else: "Statements"
    var body = "<p><a href=\"index.html#section" & $first.first &
      "\">Contents</a></p><p>" & escape(title) & "</p><ol class=\"chapter-list\">"
    for i in start ..< stop:
      let section = sections[i]
      body.add "<li><a href=\"" & sectionFile(section) & "\" data-first=\"" &
        $section.first & "\" data-last=\"" & $section.last & "\">" &
        escape(numberedTitle(section.heading)) & "</a></li>"
    body.add "</ol>" & routeFragment
    writeFile(outDir / ("chapter" & $first.first & ".html"), wrapPage(title, "catalogue", body))
    start = stop
