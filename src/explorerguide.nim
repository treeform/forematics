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
  ("Regularity (Foundation)", "ax-reg", "Every nonempty set has an element disjoint from it."),
  ("Infinity", "ax-inf", "An infinite set exists."),
  ("Choice", "ax-ac", "We can choose one element from each set in a family of nonempty sets.")
]
const derived = [
  ("Separation schema", "ax-sep", "axsep"),
  ("Empty set", "ax-nul", "axnul"),
  ("Pairing", "ax-pr", "axpr")
]

# Order from https://www.cs.ru.nl/~freek/100/ and set.mm proof labels from
# https://us.metamath.org/mm_100.html. Multiple labels cover parts or variants.
# An empty label list means the entry has no credited Metamath formalization.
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
  ("Minkowski’s convex body theorem", ""),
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
  ("Heron’s formula for the area of a triangle", "heron"),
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
  ("Morley’s trisector theorem", ""),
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
  ("Descartes’ rule of signs", "")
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
<p>Forematics uses Zermelo–Fraenkel set theory with the axiom of choice (ZFC).
<a href="https://us.metamath.org/mpeuni/mmset.html#zfcaxioms">Metamath</a>
adds these seven axioms to first-order logic with equality.</p>
<ul class="axiom-list">
"""
  for (name, label, meaning) in axioms:
    let row = "<span>" & name & "</span><small>" & meaning & "</small><code>" & label & "</code>"
    result.add "<li>" & link(page(label, "Axiom"), row) & "</li>\n"
  result.add "</ul>"

  var consequences: string
  for (name, label, proof) in derived:
    let url = page(label, "Axiom")
    if url.len == 0: continue
    consequences.add "<li>" & link(url, name & " <code>" & label & "</code>")
    if page(proof).len > 0: consequences.add link(page(proof), "Proof")
    consequences.add "</li>\n"
  if consequences.len > 0:
    result.add "<p>In this formulation, the following axioms can be proved from the seven above.</p>" &
      "<ul class=\"derived-list\">" & consequences & "</ul>"
  result.add """
</section>
<section class="reading-guide" aria-labelledby="theorems">
<h2 id="theorems">100 mathematical theorems</h2>
<p>The order follows Freek Wiedijk’s
<a href="https://www.cs.ru.nl/~freek/100/">Formalizing 100 Theorems</a>.
The <a href="https://us.metamath.org/mm_100.html">Metamath 100</a> lists proofs for 75 entries.
Select a title to open its proof. Extra labels link to other parts or versions.</p>
<ol class="theorem-list">
"""
  for number, item in hundred:
    let title = explorerformat.escape(item.title)
    var links: seq[string]
    for label in item.labels.splitWhitespace():
      let url = page(label)
      if url.len == 0: continue
      if links.len == 0: links.add link(url, title)
      links.add link(url, "<code>" & label & "</code>")
    result.add "<li id=\"theorem-" & $number & "\"><div>"
    if links.len > 0:
      result.add links[0] & "<span>" & links[1 .. ^1].join(" ") & "</span>"
    elif number == 36 and page("broucube").len > 0:
      result.add title & "<span>" & link(page("broucube"), "Unit cube version") & "</span>"
    elif number == 33 and page("flt3").len > 0 and page("flt4").len > 0:
      result.add title & "<span>Not yet formalized in full · " &
        link(page("flt3"), "n = 3") & " · " & link(page("flt4"), "n = 4") & "</span>"
    elif item.labels.len > 0:
      result.add title & "<span>Not included in this edition</span>"
    else:
      result.add title & "<span>Not yet formalized here</span>"
    result.add "</div></li>\n"
  result.add "</ol></section>"
