# Selected proofs from The Art of Computer Programming

The chapter `set-taocp.mm` in [set.mm](set.mm) contains **227 proved statements across 20 topics**, including supporting lemmas. The order follows [Donald Knuth’s volumes](https://www-cs-faculty.stanford.edu/~knuth/taocp.html). OpenAI Codex wrote the Metamath deductions for Forematics. The links below identify related formalizations and mathematical sources. The scope of each result is determined by its statement and local hypotheses.

To find a proof, search for its label followed by `$p`, for example `kncyc $p`. Read the preceding comment and any `$e` hypotheses in the same block. A hypothesis describes a condition that must be proved when applying the theorem. It adds no axiom to the database.

## Volume 1 · Fundamental Algorithms

**Fibonacci identities and recurrences · §1.2.8, equation (6) and exercises 13, 18, 20 · 10 proofs.** With initial values r and s, the Fibonacci recurrence gives `a(n+1) = r F(n) + s F(n+1)` (`knfiblin`). Adding a constant to the recurrence can be handled by shifting each term (`knfibforced`). Specializing the addition formula `knfibadd` gives `F(n)² + F(n+1)² = F(2n+1)` (`knfibsq`). A telescoping sum gives `F(0) + … + F(n) = F(n+2) − 1` (`knfibsum`). The recurrence and positivity lemmas `kneucrec` and `kneucpos` also support Volume 2’s bound for Euclid’s algorithm. See [Volume 1, pp. 84–85](https://djvu.online/file/wSxviqHwxCZUL).

**Prime generation by trial division · Algorithm P, p. 147 · 8 proofs.** For an integer candidate `N ≥ 2` and a positive integer `P < N`, suppose `floor(N/P) ≤ P`. Then `knprmstop` proves that testing all primes through P decides primality. Any larger possible divisor has square greater than N. Using the existing proof of Bertrand’s postulate, `knprmtable` shows that the largest prime below N suffices whenever it exists. Compare the [Why3 verification of Algorithm P](https://toccata.gitlabpages.inria.fr/toccata/gallery/knuth_prime_numbers.en.html).

**Huffman coding · pp. 403–404 · 8 proofs.** Moving the lighter of two weights to the deeper position cannot increase weighted path length (`knhufswap`). Contracting two siblings subtracts the sum of their weights. Given the split and contraction rules for feasible costs, `knhuflift` and `knhufopt` prove by induction that the greedy cost is feasible and minimal. The tree operations are hypotheses of this cost model. [Blanchette’s Isabelle development](https://isa-afp.org/browser_info/current/AFP/Huffman/document.pdf#page=6) gives the tree-level argument and discusses Knuth’s proof.

## Volume 2 · Seminumerical Algorithms

Page references follow [the third edition of Volume 2](https://www.informit.com/store/art-of-computer-programming-volume-2-seminumerical-9780133488807).

**Floyd’s cycle detection · §3.1, exercise 6 · 11 proofs.** In a deterministic sequence on a finite set S, `kncyc` finds a positive `n ≤ |S|` with `X(n) = X(2n)`. From a repeated state at indices `a < b`, round b down to a multiple of `b − a` to obtain a meeting time. After a meeting, `kncycentry` shows that `X(i) = X(i+n)` holds exactly when the state at i recurs later. The first equality locates the cycle entry. See the [Isabelle treatment of Floyd’s algorithm](https://isa-afp.org/browser_info/current/AFP/TortoiseHare/document.pdf).

**Congruential generators · §§3.2.1 and 3.2.1.2, pp. 11, 17 · 13 proofs.** For `X(i+1) = (a X(i) + c) mod m`, `knlcgjump` advances by an arbitrary number of steps when the integer multiplier a differs from one. To advance k steps, add `c/(a−1)` to the current state, multiply by `a^k`, subtract the same offset and reduce modulo m (equation 6). For a = 1, `knlcgper` proves the least positive return time at every index is `m/gcd(c,m)`. By `knlcgfull` this equals m exactly when c and m are coprime. This is the additive case of Theorem A.

**Fisher–Yates shuffle · §3.4.2, Algorithm P · 13 proofs.** There are `n!` histories of choices. Given a table of runs indexed by the choices already read, a permutation as the initial array, the prescribed swaps and the output read from the final array, `knshufstate` proves every intermediate array is a permutation. Backward induction in `knshuflock` shows later swaps leave the selected item in its final position. These facts discharge the placement conditions in `knshufuniform`. The resulting theorem `knshuftrace` gives each permutation exactly `1/n!` of the histories, hence probability `1/n!` for equiprobable histories. Compare [Fisher–Yates in Isabelle](https://isa-afp.org/entries/Fisher_Yates.html).

**TwoSum · §4.2.2 · 9 proofs.** In the [Møller–Knuth algorithm](https://guillaume.melquiond.fr/doc/13-bitn.pdf#page=8), six rounded operations return a pair whose real sum equals the exact input sum. The algebra is in `kntwocore`. For nonnegative inputs, `kntwosum` proves exactness of the last four operations under monotone rounding that fixes the format, exact subtraction of sufficiently close values, and representability of the doubled inputs, half the rounded sum and the first two rounding errors. Applying this result to a specific machine format requires establishing those properties.

**Binary GCD · §4.5.2, Algorithm B, pp. 338–339 · 12 proofs.** The arithmetic model halves both even operands, halves a single even operand, or replaces the larger of two unequal odd operands by half their difference. If k counts the common halvings, the value `2^k gcd(r,s)` stays constant. The proof of `knbgstep` handles both orders of the inputs. After n reductions, `knbgbound` gives `r(n) + s(n) + n ≤ r(0) + s(0)`. With an initial count of zero, `knbggcd` recovers the original GCD from the final equal operands and the saved power of two.

**Euclid’s algorithm · §4.5.3, Theorem F · 11 proofs.** Read the remainders backwards. Each new value is at least the sum of the preceding two. For `k ≥ 1` divisions on strictly decreasing positive inputs, `kneuclame` bounds the larger input below by `F(k+2)` and the smaller by `F(k+1)`. Equality in the first bound forces equality in the second. The sequence in `kneucrun` attains both bounds and ends in a division with zero remainder. For example, 13 and 8 take five divisions. Compare the [Mizar analysis of Euclid’s algorithm](https://fm.mizar.org/2019-27/pdf27-1/ntalgo_2.pdf#page=4).

## Volume 3 · Sorting and Searching

**Quicksort · §5.2.2 · 12 proofs.** Assume a uniform pivot rank, distinct keys and one comparison per nonpivot key. The resulting recurrence is the premise of `knqscost`. With `C(0) = 0` it reads

```
j C(j) = j(j−1) + sum over k = 1,…,j of [C(k−1) + C(j−k)].
```

Reversing the second sum (`knqspivot`) and taking first differences (`knqsreduce`) gives a recurrence solved by induction. The answer is `2(n+1)H(n) − 4n`, where H is the harmonic sum. The result counts key comparisons. See [the Isabelle proof for randomized Quicksort](https://isa-afp.org/entries/Quick_Sort_Cost.html).

**Comparison sorting · §5.3.1, equation (1) · 6 proofs.** If the output permutation depends only on at most D binary answers and correctly inverts each input permutation, distinct inputs need different answer sequences (`knsortinj`). Thus `n! ≤ 2^D` and `D ≥ ⌈log₂(n!)⌉` (`knsort`). For positive n, `knsortas` also gives `D ln 2 ≥ n ln n − n`. Compare the [Isabelle lower bound](https://isa-afp.org/entries/Comparison_Sort_Lower_Bound.html).

**Minimum-comparison merging · §5.3.2, equation (2) and Theorem M · 11 proofs.** An interleaving is determined by the m positions occupied by the first list. In a binary transcript model, `knmergeinfo` gives the lower bound `⌈log₂ binom(m+n,m)⌉`. For an alternating merge of L keys, grant every comparison spanning at least two ranks. Even with these extra facts no chain of comparisons can establish the order of adjacent ranks unless that pair was tested (`knmergeadj`). Theorems `knmergealt` and `knmergetight` prove that the smallest set of comparisons certifying the order by transitivity has size `L−1`. With two lists of length m this is `2m−1`. The witness certifies that particular order. A full implementation of two-way merging lies outside this model. See [Volume 3, pp. 197–198](https://djvu.online/file/9d3Krt2uvWehr).

**Zero–one principle · §5.3.4 · 13 proofs.** A wire carries a real value and the set of binary inputs on which it gives 1. Taking the lower comparator output intersects these sets, and taking the higher output forms their union. The proof starts at the input wires and derives threshold preservation for all generated wires (`kn01span`). If two outputs were reversed, thresholding at the second value would exhibit a binary counterexample. The pairwise result `kn01net` applies to every adjacent pair. See also the [Rocq verification of sorting networks](https://github.com/thery/djbsort).

**Binary search · §6.2.1, Algorithm B and Theorem B, pp. 412–414 · 14 proofs.** Probing the midpoint leaves a larger subtable of length `⌊n/2⌋` (`knbssplit`). Repeatedly taking the larger part leaves `⌊n/2^d⌋` keys after d probes. In this length model `knbsworst` and `knbsupper` establish the worst-case count `1 + ⌊log₂ n⌋` for positive n. The largest subtable is empty exactly when the d-bit transcripts can distinguish all `n+1` possible insertion gaps (`knbstime`). Compare [Knuth’s analysis in Algorithms](https://nparikh.org/assets/pdf/sipa-ai/readings/knuth-algorithms.pdf#page=4).

**Optimal binary search trees · §6.2.2 · 31 proofs.** Given the quadrangle inequality for the cost table, `knbst` bounds the optimal root between the roots for the two neighboring intervals. The new induction `knbstqi` derives the cost inequality from the minimizing recurrence and the corresponding inequalities on weights. Theorems `knbstqprefix` and `knbstqincl` prove the weight conditions for differences of nondecreasing prefix totals. Given a cost table with a minimizing split for each interval, `knbstqsearch` now shows that searching just between the neighboring roots selects the same rightmost minimizer as a full search. The induction follows Yao’s argument as presented by [Nipkow and Somogyi, sections 4–5](https://isa-afp.org/browser_info/current/AFP/Optimal_BST/document.pdf#page=12).

**Garsia–Wachs alphabetic trees · §6.2.2 · 6 proofs.** These cover the cost comparisons in Lemmas W and X. Under local optimality, `kngwpair` forces two interior leaves to have equal depth if their combined weight is strictly less than each neighboring pair’s weight. For three ordered leaves, `kngwthree` compares both possible shapes exactly. The general construction lies outside this selection. See [Verification of the Garsia–Wachs Algorithm](https://drops.dagstuhl.de/storage/00lipics/lipics-vol382-itp2026/html/LIPIcs.ITP.2026.13/LIPIcs.ITP.2026.13.html).

## Volume 4A · Combinatorial Algorithms

**Binary decision diagrams · §7.1.4 · 18 proofs.** The two restrictions of a Boolean function recover the meanings of its successors. The lemmas `knbddred` and `knbdduniq` handle redundant tests and uniqueness. In a shared layered table with fixed variable order, distinct terminal meanings and one identifier per successor pair, `knbddcan` proves by induction that equal functions at any given depth have the same identifier. For two separately allocated tables with equal root meanings, `knbddxlvl` shows that the sets of reachable meanings agree at each depth. For layers with injective meaning maps, `knbddxiso` gives a meaning-preserving bijection. The lemmas `knbddxuni` and `knbddxedge` establish uniqueness and preservation of the two labelled edges. Compare [the Coq development of shared decision diagrams](https://arxiv.org/pdf/1311.2959).

## Volume 4B · Combinatorial Algorithms

**Exact cover · §7.2.2.1, Algorithm X · 8 proofs.** Represent each row by the set of columns it covers. For any chosen required column, `knx` proves that each solution belongs to exactly one branch. Removing that row and its columns gives a solution of the reduced instance. Reinserting it reverses this reduction (`knxremove`, `knxbranch`). Theorems `knx0` and `knxdead` handle success with no remaining columns and failure at an uncovered column. The success case assumes nonempty rows. Every branch strictly decreases the finite column count (`knxstep`). See [Knuth, Dancing Links, pp. 3–4](https://arxiv.org/pdf/cs/0011047#page=3).

**Dancing links · §7.2.2.1 · 5 proofs.** Deleting and reinserting a node restores both complete pointer tables exactly when its neighbors originally linked back to it (`kndlx`). For a permutation and its inverse, `kndlxf1o` discharges this condition. The proof covers the reversible update in [Knuth’s equations (1) and (2)](https://arxiv.org/pdf/cs/0011047#page=1). The link between these pointer updates and an implementation of the exact-cover recursion remains to be verified.

**SAT certificates · §7.2.2.2 · 8 proofs.** Clauses are represented by the sets of assignments satisfying them. Each valid resolution step preserves the models of the database. Induction over the trace proves that a final empty clause certifies unsatisfiability (`knsatref`). For reverse unit propagation, `knsatrup` checks the reasoning within one clause addition and `knsatruref` handles a finite sequence of additions. These statements concern certificate soundness. For solver correctness and termination see [the verified SAT solver framework](https://link.springer.com/article/10.1007/s10817-018-9455-7).

## Foundations and verification

The chapter adds only `$p` statements with complete proofs. It uses the existing logic, syntax and definitions. The union of its set-theory dependencies is `ax-ext`, `ax-rep`, `ax-pow`, `ax-un`, `ax-reg` and `ax-inf`. The seventh allowed axiom, `ax-ac` (Choice), does not occur in these proofs or their prerequisites. At integration, a separate database with these 227 results and their prerequisites verified all 9,420 proofs without Choice.

From the project root, run `./forematics mm/set.mm` to replay the core and `python3 tests/test_foundations.py` to check the permitted assumptions and optional extensions. In the Metamath command-line verifier, the following commands check the proofs and report the axioms used by each statement in this chapter.

```text
read "mm/set.mm"
verify proof *
show trace_back kneucrec~knsatruref /axioms /match ax-*
```
