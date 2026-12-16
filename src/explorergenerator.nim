## Index labels first so that comments can link to later statements. On the
## second pass, render proofs as they are checked and discard their stacks.
import std/[os, sets, strutils, tables, tempfiles]
import explorercatalogue, explorerchapterlinks, explorerdetail, explorerformat, explorerlayout,
  explorermodel, explorersearch, explorertree

const
  siteMarker = ".forematics-explorer"
  etBookRoman = staticRead("fonts/et-book-roman.woff")
  etBookItalic = staticRead("fonts/et-book-italic.woff")
  etBookLicense = staticRead("fonts/et-book-license.txt")

proc publish(stage, dest: string) =
  let lock = dest.parentDir / ("." & dest.extractFilename & ".forematics-publish")
  if existsOrCreateDir(lock):
    raise newException(IOError, "Another publication is using " & lock)
  let backup = lock / "previous"
  defer:
    # Leave the journal intact if restoring a file also encountered an I/O error.
    if not dirExists(backup): removeDir(lock)
  if not dirExists(dest):
    moveDir(stage, dest)
    return

  var owned: HashSet[string]
  if fileExists(dest / siteMarker):
    let marker = readFile(dest / siteMarker).strip()
    if marker.startsWith("Forematics files\n"):
      for name in marker.splitLines()[1 .. ^1]:
        owned.incl(name)
    else:
      # Older editions stored only their statement count and used 100-item pages.
      let count = parseInt(marker)
      for name in ["index.html", "explorer.css", "search.html", "search.js", "search-index.js"]:
        owned.incl(name)
      for n in 1 .. count:
        owned.incl(statementFile(n))
      for page in 1 .. (count + 99) div 100:
        owned.incl("mmtheorems" & $page & ".html")
    owned.incl(siteMarker)

  var prior: seq[string]
  for kind, name in walkDir(dest, relative = true):
    if kind == pcFile and name in owned:
      prior.add(name)
    elif owned.len == 0 or fileExists(stage / name):
      raise newException(IOError, "Explorer output conflicts with existing path: " & dest / name)

  createDir(backup)
  var saved, installed: seq[string]
  try:
    for name in prior:
      moveFile(dest / name, backup / name)
      saved.add(name)
    for _, name in walkDir(stage, relative = true):
      moveFile(stage / name, dest / name)
      installed.add(name)
  except CatchableError:
    for name in installed: removeFile(dest / name)
    for name in saved: moveFile(backup / name, dest / name)
    removeDir(backup)
    raise
  removeDir(backup)

proc generateExplorer*(database, output: string, readCorpus: proc(fileName: string,
    onAssertion: proc(a: Assertion, steps: seq[ProofStep]) {.closure.},
    verifyProofs: bool, limit: int), theoremLimit = 0) =
  let dest = absolutePath(output).normalizedPath()
  createDir(dest.parentDir)
  let stage = createTempDir(".forematics-build-", "", dest.parentDir)
  defer:
    if dirExists(stage): removeDir(stage)

  var entries: seq[Assertion]
  var ctx = initFormat(database)
  proc collect(a: Assertion, steps: seq[ProofStep]) =
    entries.add(a)
    ctx.labels[a.label] = a.number
  echo "Indexing ", database
  readCorpus(database, collect, false, theoremLimit)
  if entries.len == 0:
    raise newException(ValueError, "The database contains no assertions.")

  echo "Verifying and typesetting ", entries.len, " statements"
  var trail: seq[Heading]
  let sections = sectionsIn(entries)
  var tree = initTree()
  var sectionIndex = 0
  var rendered = 0
  proc render(a: Assertion, steps: seq[ProofStep]) =
    if rendered >= entries.len or entries[rendered] != a:
      raise newException(IOError, "The database changed during generation.")
    for heading in a.headings:
      while trail.len > 0 and trail[^1].level >= heading.level:
        discard trail.pop()
      trail.add(heading)
    if a.number > sections[sectionIndex].last: inc sectionIndex
    writeDetail(stage, rendered, entries, steps, ctx, trail, sections[sectionIndex])
    tree.addStatement(stage, a, steps, ctx, sections[sectionIndex])
    inc rendered
  readCorpus(database, render, true, theoremLimit)
  if rendered != entries.len:
    raise newException(IOError, "The database changed during generation.")

  writeCatalogue(stage, entries, ctx, sections)
  writeChapterLinks(stage, sections)
  writeSearch(stage, entries, ctx)
  tree.writeTree(stage)
  writeFile(stage / "explorer.css", explorerCss)
  writeFile(stage / "et-book-roman.woff", etBookRoman)
  writeFile(stage / "et-book-italic.woff", etBookItalic)
  writeFile(stage / "et-book-license.txt", etBookLicense)
  var manifest = "Forematics files\n"
  for _, name in walkDir(stage, relative = true):
    manifest.add name & "\n"
  writeFile(stage / siteMarker, manifest)

  # Complete verification and rendering before touching the last good edition.
  publish(stage, dest)
  echo "Wrote ", dest / "index.html"
