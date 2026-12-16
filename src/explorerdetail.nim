## Static pages for individual assertions and their derivations.
import std/[algorithm, os, tables]
import std/strutils except escape
import explorermodel, explorerformat, explorerlayout, explorerproofdiff

proc splitNotes(comment: string): tuple[prose: string, notes: seq[string]] =
  ## Set.mm ends many descriptions with parenthesized editorial credits.
  ## Only move recognized trailing notes; keep mathematical prose intact.
  var finish = comment.len
  while finish > 0:
    while finish > 0 and comment[finish - 1] in Whitespace:
      dec finish
    if finish == 0 or comment[finish - 1] != ')':
      break
    var depth = 1
    var start = finish - 1
    while start > 0 and depth > 0:
      dec start
      case comment[start]
      of ')': inc depth
      of '(': dec depth
      else: discard
    if depth != 0:
      break
    let note = comment[start + 1 ..< finish - 1].splitWhitespace.join(" ")
    if not (note.startsWith("Contributed by ") or note.startsWith("Revised by ") or
            note.startsWith("Proof shortened by ") or note.startsWith("Proof revised by ") or
            note.startsWith("New usage is discouraged.") or
            note.startsWith("Proof modification is discouraged.")):
      break
    result.notes.add(note)
    finish = start
  result.prose = comment[0 ..< finish].strip
  result.notes.reverse()

proc renderProof(steps: seq[ProofStep], assertion: Assertion, ctx: FormatContext): string =
  let count = $steps.len & (if steps.len == 1: " step" else: " steps")
  result.add "<section class='proof' aria-labelledby='proof-title'><h2 id='proof-title'>Proof <small class='step-count'>" &
    count & "</small></h2><div class='table-wrap'><table class='proof-table' aria-label='Proof of " &
    escape(assertion.label) & "'><thead><tr><th scope='col'>Step</th><th scope='col'>From</th>" &
    "<th scope='col'>Reference</th><th scope='col'>Expression</th></tr></thead><tbody>"

  var hypotheses: Table[string, int]
  for i, hyp in assertion.hypotheses:
    hypotheses[hyp.label] = i + 1
  var added = newSeq[bool](steps[0].expression.len)
  for i, step in steps:
    let n = $(i + 1)
    result.add "<tr id='step-" & n & "'><th scope='row' class='step-number'>" & n &
      "</th><td class='premises'>"
    for j, p in step.premises:
      if j > 0: result.add ", "
      result.add "<a href='#step-" & $p & "'>" & $p & "</a>"
    result.add "</td><td class='rule'>"
    let label = escape(step.label)
    if step.label in ctx.labels:
      result.add "<a href='" & statementFile(ctx.labels[step.label]) & "'>" & label & "</a>"
    elif step.label in hypotheses:
      result.add "<a href='#hyp-" & $hypotheses[step.label] & "'>" & label & "</a>"
    else:
      result.add label
    # Compute each boundary once. Its deletions belong to this row and its
    # insertions belong to the next; CSS reveals only the active comparison.
    let changes =
      if i < steps.high: changedTerms(step.expression, steps[i + 1].expression)
      else: (removed: newSeq[bool](step.expression.len), added: newSeq[bool]())
    result.add "</td><td class='expression math'>" &
      proofFormula(ctx, step.expression, added, changes.removed) & "</td></tr>"
    added = changes.added
  result.add "</tbody></table></div></section>"

proc writeDetail*(outDir: string, pos: int, entries: seq[Assertion],
                  steps: seq[ProofStep], ctx: FormatContext, trail: seq[Heading], section: Section) =
  let
    assertion = entries[pos]
    label = escape(assertion.label)
    nearby = sectionFile(section) & "#mm" & $assertion.number & "s"
    backlink =
      if section.heading.number.len > 0: "Back to § " & escape(section.heading.number)
      else: "Back to statements"
    (prose, notes) = splitNotes(assertion.comment)
  var html = "<article class='detail'><p class='eyebrow'>" &
    escape(assertion.kind) & " &nbsp;·&nbsp; № " & $assertion.number & "</p><h1>" & label & "</h1>"
  if prose.len != 0 or trail.len != 0 or notes.len != 0:
    html.add "<div class='columns'><div class='detail-description'>" & description(ctx, prose) & "</div>"
    if trail.len != 0 or notes.len != 0:
      html.add "<aside class='margin'>"
      if trail.len != 0:
        html.add "<p class='section-label'>Section</p><ol class='section-trail'>"
        for heading in trail:
          html.add "<li>" & escape(numberedTitle(heading)) & "</li>"
        html.add "</ol>"
      if notes.len != 0:
        html.add "<div class='attribution'>"
        for note in notes: html.add description(ctx, note)
        html.add "</div>"
      html.add "</aside>"
    html.add "</div>"

  html.add "<section class='statement-block' aria-labelledby='statement-title'><h2 id='statement-title'>Statement</h2>"
  if assertion.hypotheses.len != 0:
    html.add "<h3 class='section-label'>Hypotheses</h3><dl class='hypotheses'>"
    for i, hyp in assertion.hypotheses:
      html.add "<div id='hyp-" & $(i + 1) & "'><dt>" & escape(hyp.label) & "</dt><dd class='math'>" &
        formula(ctx, hyp.expression) & "</dd></div>"
    html.add "</dl><h3 class='section-label'>Conclusion</h3>"
  html.add "<div class='statement-formula math'>" & formula(ctx, assertion.expression) & "</div>"
  if assertion.distinctVars.len != 0:
    html.add "<h3 class='section-label'>Distinct variable pairs</h3><p class='distinct-vars math'>"
    for i, pair in assertion.distinctVars:
      if i > 0: html.add ", "
      html.add "<span>(" & formula(ctx, @[pair[0]]) & ", " & formula(ctx, @[pair[1]]) & ")</span>"
    html.add "</p>"
  html.add "</section>"
  if steps.len != 0:
    html.add renderProof(steps, assertion, ctx)

  html.add "<nav class='pagination' aria-label='Statement navigation'>"
  if pos > 0:
    let prev = entries[pos - 1]
    html.add "<a rel='prev' href='" & statementFile(prev.number) & "'>← " & escape(prev.label) & "</a>"
  html.add "<a href='" & nearby & "'>" & backlink & "</a>"
  if pos + 1 < entries.len:
    let following = entries[pos + 1]
    html.add "<a rel='next' href='" & statementFile(following.number) & "'>" &
      escape(following.label) & " →</a>"
  html.add "</nav></article>"
  writeFile(outDir / statementFile(assertion.number),
    wrapPage(assertion.label & " · " & assertion.kind, "theorem", html))
