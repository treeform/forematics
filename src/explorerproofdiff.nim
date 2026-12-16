## Align Metamath tokens in source order. Each unpaired token is one change.
import std/sequtils

proc containedAt(haystack, needle: openArray[string]): int =
  for start in 0 .. haystack.len - needle.len:
    var matched = 0
    while matched < needle.len and haystack[start + matched] == needle[matched]:
      inc matched
    if matched == needle.len: return start
  return -1

proc lcsLengths(a, b: openArray[string], backwards: static bool): seq[int] =
  ## Lengths of the longest common subsequences with each prefix (or suffix)
  ## of b. Updating one row bounds memory even for very long expressions.
  result = newSeq[int](b.len + 1)
  for i in 0 ..< a.len:
    let term = when backwards: a[a.high - i] else: a[i]
    var diagonal = 0
    for j in 0 ..< b.len:
      let old = result[j + 1]
      let k = when backwards: b.high - j else: j
      if term == b[k]:
        result[j + 1] = diagonal + 1
      elif result[j] > old:
        result[j + 1] = result[j]
      diagonal = old

proc bestSplit(a, b: openArray[string], middle: int): int =
  # Hirschberg's split: an optimal alignment crosses the middle of a at
  # the position in b with the greatest combined prefix and suffix score.
  let left = lcsLengths(a.toOpenArray(0, middle - 1), b, false)
  let right = lcsLengths(a.toOpenArray(middle, a.high), b, true)
  var best = -1
  for k in 0 .. b.len:
    let length = left[k] + right[b.len - k]
    if length > best:
      best = length
      result = k

proc align(a, b: openArray[string], aOffset, bOffset: int,
           removed, added: var seq[bool]) =
  var start = 0
  var aEnd = a.len
  var bEnd = b.len
  while start < min(aEnd, bEnd) and a[start] == b[start]:
    removed[aOffset + start] = false
    added[bOffset + start] = false
    inc start
  while start < min(aEnd, bEnd) and a[aEnd - 1] == b[bEnd - 1]:
    dec aEnd
    dec bEnd
    removed[aOffset + aEnd] = false
    added[bOffset + bEnd] = false

  if start == aEnd or start == bEnd: return
  if aEnd - start == 1 or bEnd - start == 1:
    for i in start ..< aEnd:
      for j in start ..< bEnd:
        if a[i] == b[j]:
          removed[aOffset + i] = false
          added[bOffset + j] = false
          return
    return

  let middle = (aEnd - start) div 2
  let split = start + bestSplit(a.toOpenArray(start, aEnd - 1),
    b.toOpenArray(start, bEnd - 1), middle)
  let aMid = start + middle
  if start < split:
    align(a.toOpenArray(start, aMid - 1), b.toOpenArray(start, split - 1),
      aOffset + start, bOffset + start, removed, added)
  if split < bEnd:
    align(a.toOpenArray(aMid, aEnd - 1), b.toOpenArray(split, bEnd - 1),
      aOffset + aMid, bOffset + split, removed, added)

proc changedTerms*(before, after: openArray[string]): tuple[removed, added: seq[bool]] =
  result.removed = newSeqWith(before.len, true)
  result.added = newSeqWith(after.len, true)
  if before.len == 0 or after.len == 0: return

  # Match a shared typecode, then prefer a whole, contiguous subexpression.
  # This keeps the consequent's own parentheses together in modus ponens.
  let first = ord(before[0] == after[0])
  if first == 1:
    result.removed[0] = false
    result.added[0] = false
  if first == min(before.len, after.len): return
  if before.len != after.len:
    let shorterBefore = before.len < after.len
    let offset =
      if shorterBefore:
        containedAt(after.toOpenArray(first, after.high), before.toOpenArray(first, before.high))
      else:
        containedAt(before.toOpenArray(first, before.high), after.toOpenArray(first, after.high))
    if offset >= 0:
      let beforeStart = if shorterBefore: first else: first + offset
      let afterStart = if shorterBefore: first + offset else: first
      for i in 0 ..< min(before.len, after.len) - first:
        result.removed[beforeStart + i] = false
        result.added[afterStart + i] = false
      return

  align(before.toOpenArray(first, before.high), after.toOpenArray(first, after.high),
    first, first, result.removed, result.added)

  # When positional replacements are just as short an edit, preserve the
  # layout of parallel expressions such as (φ → ψ) and (ψ → χ).
  if before.len == after.len:
    var positionalMatches, alignedMatches = 0
    for i in 0 ..< before.len:
      if before[i] == after[i]: inc positionalMatches
      if not result.removed[i]: inc alignedMatches
    if positionalMatches == alignedMatches:
      for i in 0 ..< before.len:
        let changed = before[i] != after[i]
        result.removed[i] = changed
        result.added[i] = changed
