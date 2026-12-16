## Public data shared by the Metamath reader and the static HTML generator.
type
  Heading* = object
    level*: int           ## 1 = part, 2 = chapter, 3 = section, 4 = subsection.
    title*, comment*, number*: string

  Hypothesis* = object
    label*: string
    expression*: seq[string]

  Assertion* = object
    number*: int          ## One-based database order across both $a and $p.
    label*, kind*: string ## Kind is Theorem, Axiom, Definition, or Syntax.
    comment*: string
    expression*: seq[string]
    hypotheses*: seq[Hypothesis]
    distinctVars*: seq[(string, string)]
    headings*: seq[Heading] ## New headings introduced before this assertion.

  ProofStep* = object
    label*: string
    expression*: seq[string]
    premises*: seq[int]   ## One-based positions in the displayed proof.

  Section* = object
    part*, chapter*, heading*: Heading
    first*, last*, theorems*: int

proc statementFile*(number: int): string = "th" & $number & ".html"

proc sectionFile*(section: Section): string = "section" & $section.first & ".html"

proc numberedTitle*(heading: Heading): string =
  if heading.number.len > 0: heading.number & " " & heading.title
  else: heading.title

proc sectionsIn*(entries: seq[Assertion]): seq[Section] =
  ## Preserve any introductory statements before the first named section.
  var part, chapter: Heading
  for a in entries:
    var heading: Heading
    for h in a.headings:
      case h.level
      of 1:
        part = h
        chapter = Heading()
      of 2: chapter = h
      of 3: discard
      else: continue
      heading = h
    if heading.level > 0:
      result.add Section(part: part, chapter: chapter, heading: heading, first: a.number)
    elif result.len == 0:
      result.add Section(heading: Heading(title: "Statements"), first: a.number)
    result[^1].last = a.number
    if a.kind == "Theorem": inc result[^1].theorems
