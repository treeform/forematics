## Typesetting and prose for the static proof explorer.
import std/[strutils, tables]
from std/unicode import Rune, toUTF8
import explorermodel

type
  FormatContext* = object
    labels*: Table[string, int]
    glyphs: Table[string, string] # Pre-rendered HTML for each math token

proc addEscaped(text: var string, ch: char) =
  case ch
  of '&': text.add "&amp;"
  of '<': text.add "&lt;"
  of '>': text.add "&gt;"
  of '"': text.add "&quot;"
  of '\'': text.add "&#39;"
  else: text.add ch

proc escape*(s: string): string =
  result = newStringOfCap(s.len)
  for ch in s:
    result.addEscaped ch

proc readEntity(s: string, pos: var int): string =
  ## Numeric characters are stored as UTF-8. Named references pass through
  ## as a single HTML character reference, which browsers decode as text.
  let stop = s.find(';', pos + 1, min(pos + 40, s.high))
  if stop > pos + 1:
    let name = s[pos + 1 ..< stop]
    if name[0] == '#' and name.len > 1:
      try:
        var code: int
        if name[1] in {'x', 'X'} and name.len in 3..8 and
            name[2..^1].allCharsInSet(HexDigits):
          code = parseHexInt(name[2..^1])
        elif name.len <= 8 and name[1..^1].allCharsInSet(Digits):
          code = parseInt(name[1..^1])
        if code in 1..0x10ffff and code notin 0xd800..0xdfff:
          pos = stop + 1
          return escape(Rune(code).toUTF8)
      except ValueError:
        discard
    elif name[0] in Letters and name.allCharsInSet(Letters + Digits):
      pos = stop + 1
      return "&" & name & ";"
  inc pos
  result = "&amp;"

proc glyphHtml(value: string): string =
  ## Preserve typographic distinctions using only our own markup. In
  ## particular, source-defined styles, URLs and attributes never enter HTML.
  var
    pos = 0
    spans: seq[string]
  while pos < value.len:
    if value[pos] == '&':
      result.add readEntity(value, pos)
    elif value[pos] == '<' and pos + 1 < value.len and
        value[pos + 1] in Letters + {'/'}:
      let stop = value.find('>', pos + 1)
      if stop == -1:
        result.add "&lt;"
        inc pos
        continue
      let tag = value[pos + 1 ..< stop].toLowerAscii
      let name = tag.splitWhitespace()[0]
      case name
      of "sup", "/sup", "sub", "/sub", "b", "/b", "i", "/i",
          "u", "/u", "small", "/small":
        result.add "<" & name & ">"
      of "span":
        if "symvar" in tag:
          result.add "<u>"
          spans.add "</u>"
        else:
          spans.add ""
      of "/span":
        if spans.len > 0: result.add spans.pop()
      else: discard
      pos = stop + 1
    else:
      result.addEscaped value[pos]
      inc pos

type
  DefToken = object
    value: string
    quoted: bool

proc nextToken(source: string, pos: var int, stop: int): DefToken =
  ## The $t language has C-style comments, both quote styles and doubled
  ## quotes inside strings. A semicolon can be part of a quoted entity.
  while pos < stop:
    if source[pos] in Whitespace:
      inc pos
    elif source.continuesWith("/*", pos):
      let close = source.find("*/", pos + 2, stop - 1)
      pos = if close == -1: stop else: close + 2
    else:
      break
  if pos >= stop: return
  if source[pos] in {'\'', '"'}:
    result.quoted = true
    let quote = source[pos]
    inc pos
    while pos < stop:
      if source[pos] == quote:
        inc pos
        if pos >= stop or source[pos] != quote: break
      result.value.add source[pos]
      inc pos
  elif source[pos] in Letters + Digits:
    let start = pos
    while pos < stop and source[pos] in Letters + Digits: inc pos
    result.value = source[start ..< pos]
  else:
    result.value = $source[pos]
    inc pos

proc readTypesetting(ctx: var FormatContext, source: string, start, stop: int) =
  var pos = start
  while pos < stop:
    let directive = nextToken(source, pos, stop)
    if directive.quoted or directive.value != "althtmldef": continue
    let
      token = nextToken(source, pos, stop)
      keyword = nextToken(source, pos, stop)
    if not token.quoted or keyword.quoted or keyword.value != "as": continue
    var
      literal = nextToken(source, pos, stop)
      value = ""
    while literal.quoted:
      value.add literal.value
      let separator = nextToken(source, pos, stop)
      if not separator.quoted and separator.value == ";":
        ctx.glyphs[token.value] = glyphHtml(value)
        break
      if separator.quoted or separator.value != "+": break
      literal = nextToken(source, pos, stop)

proc initFormat*(databasePath: string): FormatContext =
  let source = readFile(databasePath)
  var pos = 0
  while pos < source.len:
    let open = source.find("$(", pos)
    if open == -1: break
    let close = source.find("$)", open + 2)
    if close == -1: break
    var start = open + 2
    while start < close and source[start] in Whitespace: inc start
    if source.continuesWith("$t", start) and
        start + 2 < close and source[start + 2] in Whitespace:
      result.readTypesetting(source, start + 2, close)
    pos = close + 2

proc formulaRun(ctx: FormatContext, tokens: openArray[string]): string =
  ## althtmldef controls spacing, e.g. spaces around arrows but none
  ## between a quantifier and its bound variable.
  for token in tokens:
    let glyph = ctx.glyphs.getOrDefault(token)
    if glyph.len > 0:
      result.add glyph
    else:
      result.add ' '
      result.add escape(token)
      result.add ' '

proc formula*(ctx: FormatContext, tokens: openArray[string]): string =
  ctx.formulaRun(tokens).strip()

proc inference*(ctx: FormatContext, a: Assertion): string =
  for i, hyp in a.hypotheses:
    if i > 0: result.add " &amp; "
    result.add formula(ctx, hyp.expression)
  if a.hypotheses.len > 0: result.add " ⇒ "
  result.add formula(ctx, a.expression)

proc proofFormula*(ctx: FormatContext, tokens: seq[string],
                   added, removed: seq[bool]): string =
  ## Each run can belong to either adjacent comparison, or both. Preserve
  ## the corpus's inter-token spacing across the span boundaries.
  var first = 0
  while first < tokens.len:
    var finish = first + 1
    while finish < tokens.len and added[finish] == added[first] and
        removed[finish] == removed[first]:
      inc finish
    if added[first] or removed[first]:
      let classes =
        if added[first] and removed[first]: "diff-added diff-removed"
        elif added[first]: "diff-added"
        else: "diff-removed"
      result.add "<span class='" & classes & "'>"
    let glyphs = ctx.formulaRun(tokens.toOpenArray(first, finish - 1))
    result.add glyphs.strip(leading = first == 0, trailing = finish == tokens.len)
    if added[first] or removed[first]: result.add "</span>"
    first = finish

proc paragraphs(comment: string): seq[string] =
  var current = ""
  for line in comment.splitLines:
    let words = line.strip()
    if words.len == 0:
      if current.len > 0:
        result.add current
        current = ""
    else:
      if current.len > 0: current.add ' '
      current.add words
  if current.len > 0: result.add current

const credits = ["(Contributed by ", "(Revised by ", "(Proof shortened by ",
    "(Proof modification is discouraged", "(New usage is discouraged"]

proc creditStart(s: string): int =
  result = s.len
  for prefix in credits:
    let pos = s.find(prefix)
    if pos >= 0: result = min(result, pos)

proc readMath(s: string, pos: var int): string =
  ## A doubled backtick inside quoted Metamath math is a literal backtick.
  let begin = pos
  inc pos
  while pos < s.len:
    if s[pos] == char(96):
      inc pos
      if pos == s.len or s[pos] != char(96): return
    result.add s[pos]
    inc pos
  pos = begin + 1
  result.setLen(0)

proc addReference(ctx: FormatContext, result: var string, s: string,
                  pos: var int) =
  let begin = pos
  inc pos
  while pos < s.len and s[pos] in Whitespace: inc pos
  let start = pos
  while pos < s.len and s[pos] in Letters + Digits + {'-', '_', '.'}: inc pos
  var stop = pos
  while stop > start:
    let label = s[start ..< stop]
    let number = ctx.labels.getOrDefault(label)
    if number > 0:
      result.add "<a href=\"th" & $number & ".html\">" & escape(label) & "</a>"
      pos = stop
      return
    if s[stop - 1] != '.': break
    dec stop
  pos = begin + 1
  result.add '~'

const
  inlineTags = ["b", "i", "u", "strong", "em", "sub", "sup", "code"]
  blockTags = ["p", "ul", "ol", "li", "table", "tr", "td", "th", "pre"]

proc proseHtml(ctx: FormatContext, s: string, inlineOnly: bool): string =
  var
    pos = 0
    emphasisEnd = -1
    authoredHtml = false
    openTags: seq[string]
  while pos < s.len:
    if s.continuesWith("<HTML>", pos):
      authoredHtml = true
      pos += 6
    elif authoredHtml and s.continuesWith("</HTML>", pos):
      while openTags.len > 0: result.add "</" & openTags.pop() & ">"
      authoredHtml = false
      pos += 7
    elif authoredHtml and s[pos] == '<' and pos + 1 < s.len and
        s[pos + 1] in Letters + {'/'} and s.find('>', pos + 1) >= 0:
      let stop = s.find('>', pos + 1)
      var start = pos + 1
      let close = s[start] == '/'
      if close: inc start
      var finish = start
      while finish < stop and s[finish] in Letters + Digits: inc finish
      let name = s[start ..< finish].toLowerAscii
      if name == "br" and not close:
        result.add(if inlineOnly: " " else: "<br>")
      elif name in inlineTags or (name in blockTags and not inlineOnly):
        if not close:
          result.add "<" & name & ">"
          openTags.add name
        elif name in openTags:
          while openTags.len > 0:
            let tag = openTags.pop()
            result.add "</" & tag & ">"
            if tag == name: break
      elif inlineOnly and name in blockTags:
        result.add " "
      pos = stop + 1
    elif authoredHtml and s[pos] == '&':
      result.add readEntity(s, pos)
    elif s[pos] == char(96):
      if pos + 1 < s.len and s[pos + 1] == char(96):
        result.add char(96)
        pos += 2
      else:
        let math = readMath(s, pos)
        if math.len == 0: result.add char(96)
        else:
          result.add "<span class=\"math\">" & ctx.formula(math.splitWhitespace()) & "</span>"
    elif pos == emphasisEnd:
      result.add "</em>"
      emphasisEnd = -1
      inc pos
    elif not authoredHtml and emphasisEnd == -1 and s[pos] == '_' and
        (pos == 0 or s[pos - 1] in Whitespace + {'(', '"', '\''}) and
        pos + 1 < s.len and s[pos + 1] in Letters:
      # Metamath prose uses underscores for emphasis and doubles a literal
      # underscore. Limit a candidate to a phrase with an actual closing mark.
      let close = s.find('_', pos + 1)
      if close >= 0 and (close + 1 == s.len or
          s[close + 1] notin Letters + Digits + {'_'}) and
          s[close - 1] notin Whitespace and
          s[pos + 1 ..< close].allCharsInSet(Letters + Digits + {' ', '\'', '-'}):
        result.add "<em>"
        emphasisEnd = close
      else:
        result.add '_'
      inc pos
    elif s.continuesWith("__", pos):
      result.add '_'
      pos += 2
    elif s.continuesWith("~~", pos):
      result.add '~'
      pos += 2
    elif s[pos] == '~' and pos + 1 < s.len and s[pos + 1] in Whitespace:
      addReference(ctx, result, s, pos)
    elif s[pos] in Whitespace:
      while pos < s.len and s[pos] in Whitespace: inc pos
      if pos < s.len and s[pos] notin {'.', ',', ';', ':', '!', '?', ')'}:
        result.add ' '
    else:
      result.addEscaped s[pos]
      inc pos
  while openTags.len > 0: result.add "</" & openTags.pop() & ">"

proc description*(ctx: FormatContext, comment: string): string =
  for paragraph in paragraphs(comment):
    let cut = creditStart(paragraph)
    if cut > 0:
      let body = ctx.proseHtml(paragraph[0 ..< cut].strip(), false)
      var hasBlock = false
      for tag in blockTags:
        if "<" & tag & ">" in body:
          hasBlock = true
          break
      if hasBlock: result.add "<div class=\"paragraph\">" & body & "</div>"
      else: result.add "<p>" & body & "</p>"
    if cut < paragraph.len:
      result.add "<p class=\"attribution\">" & ctx.proseHtml(paragraph[cut..^1], true) & "</p>"

proc synopsis*(ctx: FormatContext, comment: string): string =
  ## Take the first sentence or a short passage, always keeping math intact.
  let blocks = paragraphs(comment)
  if blocks.len == 0: return
  let text = blocks[0]
  let stop = creditStart(text)
  var pos = 0
  while pos < stop:
    if text[pos] == char(96):
      discard readMath(text, pos)
      continue
    if text[pos] == '.' and
        (pos + 1 == stop or text[pos + 1] in Whitespace):
      inc pos
      break
    if pos >= 190 and text[pos] in Whitespace: break
    inc pos
  result = ctx.proseHtml(text[0 ..< pos].strip(), true)
  if pos < stop and pos > 0 and text[pos - 1] != '.': result.add "…"
