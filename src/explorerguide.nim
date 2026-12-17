## Reading paths for the set.mm catalogue. Resolve labels in the edition being
## built, since adding a proof can change every subsequent page number.
import std/[strutils, tables]
import explorerformat, explorermodel

# https://us.metamath.org/mpeuni/mmset.html#zfcaxioms
const axioms = [
  ("Extensionality", "ax-ext", "Sets with the same elements are equal."),
  ("Replacement schema", "ax-rep", "The image of a set under a function is a set."),
  ("Power set", "ax-pow", "The subsets of a set form a set."),
  ("Union", "ax-un", "The union of a set of sets is a set."),
  ("Regularity", "ax-reg", "Every nonempty set has an element disjoint from it."),
  ("Infinity", "ax-inf", "An infinite set exists."),
  ("Choice", "ax-ac", "We can choose one element from each set in a family of nonempty sets.")
]

# Order from https://www.cs.ru.nl/~freek/100/ and proof labels from
# https://us.metamath.org/mm_100.html plus the Forematics collection.
# Multiple labels can cover parts or variants of the same theorem.
const hundred: array[1..100, tuple[title, labels: string]] = [
  ("Irrationality of √2", "sqrt2irr"),
  ("Fundamental theorem of algebra", "fta"),
  ("Countability of the rational numbers", "qnnen"),
  ("Pythagorean theorem", "pythag cphpyth"),
  ("Prime number theorem", "pnt pnt2 pnt3"),
  ("Gödel’s incompleteness theorem", ""),
  ("Quadratic reciprocity", "lgsquad"),
  ("Impossibility of trisecting an arbitrary angle and doubling the cube", "trisecnconstr 2sqr3nconstr"),
  ("Area of a circle", "areacirc"),
  ("Euler’s generalization of Fermat’s little theorem", "eulerth"),
  # 11–20
  ("Infinitude of primes", "infpn2"),
  ("Independence of the parallel postulate", ""),
  ("Euler’s polyhedron formula", ""),
  ("Euler’s sum of reciprocal squares (Basel problem)", "basel"),
  ("Fundamental theorem of calculus", "ftc1 ftc2"),
  ("Insolvability of the general quintic and higher degrees by radicals", ""),
  ("De Moivre’s formula", "demoivre demoivreALT"),
  ("Liouville’s theorem and the construction of transcendental numbers", "aaliou aaliou3"),
  ("Lagrange’s four-square theorem", "4sq"),
  ("Primes congruent to 1 modulo 4 are sums of two squares", "2sq"),
  # 21–30
  ("Green’s theorem", ""),
  ("Uncountability of the real numbers", "ruc"),
  ("Formula for Pythagorean triples", "pythagtrip"),
  ("Independence of the continuum hypothesis", ""),
  ("Cantor–Schröder–Bernstein theorem", "sbth"),
  ("Leibniz’s series for π", "leibpi"),
  ("Angle sum of a triangle", "ang180"),
  ("Pascal’s hexagon theorem", ""),
  ("Feuerbach’s theorem", ""),
  ("Bertrand’s ballot problem", "ballotth"),
  # 31–40
  ("Ramsey’s theorem", "ramsey"),
  ("Four color theorem", ""),
  ("Fermat’s last theorem", ""),
  ("Divergence of the harmonic series", "harmonic"),
  ("Taylor’s theorem", "taylth"),
  ("Brouwer’s fixed point theorem", ""),
  ("Solution of the cubic equation", "cubic"),
  ("Arithmetic–geometric mean inequality", "amgm"),
  ("Solutions of Pell’s equation", "rmxycomplete"),
  ("Minkowski’s convex body theorem", "minkowski"),
  # 41–50
  ("Puiseux’s theorem", ""),
  ("Sum of the reciprocals of triangular numbers", "trirecip"),
  ("Isoperimetric theorem", ""),
  ("Binomial theorem", "binom"),
  ("Euler’s partition theorem", "eulerpart"),
  ("Solution of the general quartic equation", "quart"),
  ("Central limit theorem", ""),
  ("Dirichlet’s theorem on primes in arithmetic progressions", "dirith"),
  ("Cayley–Hamilton theorem", "cayleyhamilton"),
  ("There are five Platonic solids", ""),
  # 51–60
  ("Wilson’s theorem", "wilth"),
  ("Number of subsets of a set", "pw2en"),
  ("Transcendence of π", ""),
  ("Seven bridges of Königsberg", "konigsberg"),
  ("Intersecting chords theorem", "chordthm"),
  ("Hermite–Lindemann theorem", ""),
  ("Heron’s formula for the area of a triangle", "heron heronaread"),
  ("Formula for the number of combinations", "hashbc"),
  ("Laws of large numbers", ""),
  ("Bézout’s identity", "bezout"),
  # 61–70
  ("Ceva’s theorem", "cevath"),
  ("Fair games theorem", ""),
  ("Cantor’s theorem on power sets", "canth2"),
  ("L’Hôpital’s rule", "lhop"),
  ("Isosceles triangle theorem", "isosctr"),
  ("Sum of a geometric series", "geoser"),
  ("Transcendence of e", "etransc"),
  ("Sum of an arithmetic series (1 + 2 + ⋯ + n)", "arisum"),
  ("Euclid’s algorithm for the greatest common divisor", "eucalg"),
  ("Euclid–Euler theorem on even perfect numbers", "perfect"),
  # 71–80
  ("Lagrange’s theorem on the order of a subgroup", "lagsubg lagsubg2"),
  ("Sylow’s theorems", "sylow1 sylow2 sylow2b sylow3"),
  ("Erdős–Szekeres theorem on monotone subsequences", "erdsze erdsze2"),
  ("Principle of mathematical induction", "finds findes nnind"),
  ("Mean value theorem", "mvth"),
  ("Convergence of Fourier series", "fourier"),
  ("Sum of kth powers", "fsumkthpow"),
  ("Cauchy–Schwarz inequality", "ipcau"),
  ("Intermediate value theorem", "ivth ivth2"),
  ("Fundamental theorem of arithmetic", "1arith2"),
  # 81–90
  ("Divergence of the sum of reciprocals of primes", "prmrec"),
  ("Littlewood’s dissection of cubes", ""),
  ("Friendship theorem", "friendship"),
  ("Morley’s trisector theorem", "morleyConnes morleyTrig"),
  ("Divisibility rule for 3", "3dvds"),
  ("Lebesgue measure and integration", "itgcl"),
  ("Desargues’s theorem", "dath"),
  ("Formula for derangements", "derangfmla subfaclim"),
  ("Factor and remainder theorems", "facth plyrem"),
  ("Stirling’s formula", "stirling"),
  # 91–100
  ("Triangle inequality", "abstrii"),
  ("Pick’s theorem", ""),
  ("Birthday problem", "birthday"),
  ("Law of cosines", "lawcos"),
  ("Ptolemy’s theorem", "ptolemy"),
  ("Principle of inclusion–exclusion", "incexc"),
  ("Cramer’s rule", "cramer"),
  ("Bertrand’s postulate", "bpos"),
  ("Buffon’s needle problem", ""),
  ("Descartes’ rule of signs", "descartesg")
]

# These proofs establish narrower claims than the corresponding guide titles.
const partialProofs = [
  (6, "prvncefirst", "First theorem with a derivation checker"),
  (16, "abelruffini5", "Generic monic quintic"),
  (28, "pascalbr", "Bracket identity"),
  (33, "flt3", "n = 3"),
  (33, "flt4", "n = 4"),
  (36, "broucube", "Unit cube version")
]

proc readingGuide*(entries: seq[Assertion], ctx: FormatContext): string =
  proc page(label: string, kind = "Theorem"): string =
    let n = ctx.labels.getOrDefault(label)
    if n > 0 and entries[n - 1].kind == kind:
      result = statementFile(n)

  proc link(url, text: string): string =
    "<a href=\"" & url & "\">" & text & "</a>"

  # Omit the set.mm guide in unrelated databases and short logic previews.
  for (_, label, _) in axioms:
    if page(label, "Axiom").len == 0: return

  result = """
<nav class="guide-nav" aria-label="Proof Explorer shortcuts">
  <a href="#zfc">ZFC axioms</a>
  <a href="#theorems">100 theorems</a>
  <a href="#contents">Contents</a>
</nav>
<section class="reading-guide" aria-labelledby="zfc">
<h2 id="zfc">Axioms of ZFC</h2>
<p>In Forematics, mathematics starts with
<a href="https://us.metamath.org/mpeuni/mmset.html#zfcaxioms">these seven axioms</a>
of Zermelo–Fraenkel set theory with the axiom of choice (ZFC).</p>
<ul class="axiom-list">
"""
  for (name, label, meaning) in axioms:
    let row = "<span>" & name & "</span><small>" & meaning & "</small><code>" & label & "</code>"
    result.add "<li>" & link(page(label, "Axiom"), row) & "</li>\n"
  result.add """
</ul></section>
<section class="reading-guide" aria-labelledby="theorems">
<h2 id="theorems">100 mathematical theorems</h2>
<p>The order follows Freek Wiedijk’s
<a href="https://www.cs.ru.nl/~freek/100/">Formalizing 100 Theorems</a>.
Proofs come from the <a href="https://us.metamath.org/mm_100.html">Metamath 100</a>
and the Forematics collection.
Select a title to open its proof. Extra labels link to other parts or versions.</p>
"""
  var
    rows: string
    proved, partial: int
  for number, item in hundred:
    let title = explorerformat.escape(item.title)
    var links: seq[string]
    for label in item.labels.splitWhitespace():
      let url = page(label)
      if url.len == 0: continue
      if links.len == 0: links.add link(url, title)
      links.add link(url, "<code>" & label & "</code>")
    rows.add "<li id=\"theorem-" & $number & "\"><div>"
    if links.len > 0:
      inc proved
      rows.add links[0] & "<span>" & links[1 .. ^1].join(" ") & "</span>"
    else:
      rows.add title & "<span>"
      for (n, label, scope) in partialProofs:
        if n != number: continue
        let url = page(label)
        if url.len > 0: links.add link(url, scope)
      if links.len > 0:
        inc partial
        rows.add "Partial · " & links.join(" · ")
      elif item.labels.len > 0:
        rows.add "Not included in this edition"
      else:
        rows.add "Not yet formalized here"
      rows.add "</span>"
    rows.add "</div></li>\n"
  result.add "<p><strong>" & $proved & " of 100 proved in this edition</strong> · " &
    $partial & " partial · " & $(hundred.len - proved - partial) & " missing</p>\n"
  result.add "<ol class=\"theorem-list\">\n" & rows & "</ol></section>"
