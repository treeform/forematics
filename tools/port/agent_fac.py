"""Factorials: strict monotonicity, the values 1, injectivity and lower
bounds, in closed form."""
AUTHOR = "opus"
FB = "Mathlib.Data.Nat.Factorial.Basic"


def thm(label, lean, text, ante, concl, steps):
    """Packs one closed theorem."""
    return dict(
        label=label, lean=lean, module=FB, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def ad(name, src, ctx, body):
    """Weakens ` ( A -> body ) ` to ` ( ctx -> body ) ` with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {body} )")


F = "( ! ` N )"
FM = "( ! ` M )"
A1 = "( N e. NN /\\ M e. NN0 )"
C1 = f"( {A1} /\\ N < M )"

faclt = thm(
    "faclt", "factorial__lt",
    "The factorial function is strictly increasing on the nonnegative "
    "integers from 1 on.  Compare ~ facwordi .",
    A1, f"( {F} < {FM} <-> N < M )",
    [
        ("n", "simpl", "", f"|- ( {A1} -> N e. NN )"),
        ("m", "simpr", "", f"|- ( {A1} -> M e. NN0 )"),
        ("n0", "nnnn0d", "n"),
        ("nr", "nnred", "n"),
        ("mr", "nn0red", "m"),
        ("fn", "faccld", "n0"),
        ("fm", "faccld", "m"),
        ("fnr", "nnred", "fn"),
        ("fmr", "nnred", "fm"),
        ("fwi", "facwordi", "", "|- ( ( M e. NN0 /\\ N e. NN0 /\\ M <_ N ) "
         f"-> {FM} <_ {F} )"),
        ("fwa", "3expia", "fwi"),
        ("fw", "syl2anc", "m n0 fwa"),
        ("l1", "lenltd", "mr nr"),
        ("l2", "lenltd", "fmr fnr"),
        ("fw2", "3imtr3d", "fw l1 l2"),
        ("fwd", "con4d", "fw2"),
        ("bi", "nn0ltp1le", "", "|- ( ( N e. NN0 /\\ M e. NN0 ) -> "
         "( N < M <-> ( N + 1 ) <_ M ) )"),
        ("b1", "syl2anc", "n0 m bi"),
        ("n1i", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("n1", "syl", "n0 n1i"),
        ("n1r", "nn0red", "n1"),
        ("w2i", "facwordi", "", "|- ( ( ( N + 1 ) e. NN0 /\\ M e. NN0 /\\ "
         f"( N + 1 ) <_ M ) -> ( ! ` ( N + 1 ) ) <_ {FM} )"),
        ("w2a", "3expia", "w2i"),
        ("w2", "syl2anc", "n1 m w2a"),
        ("s1", "sylbid", "b1 w2"),
        ("p1i", "facp1", "", f"|- ( N e. NN0 -> ( ! ` ( N + 1 ) ) = "
         f"( {F} x. ( N + 1 ) ) )"),
        ("p1", "syl", "n0 p1i"),
        ("o", "1red", "", f"|- ( {A1} -> 1 e. RR )"),
        ("ge", "nnge1d", "n"),
        ("lt", "ltp1d", "nr"),
        ("g1", "lelttrd", "o nr n1r ge lt"),
        ("fnp", "nnrpd", "fn"),
        ("g2", "ltmulgt11d", "n1r fnp"),
        ("g3", "mpbid", "g1 g2"),
        ("g4", "breqtrrd", "g3 p1"),
        ("f1", "faccld", "n1"),
        ("f1r", "nnred", "f1"),
        ("c1", "imp", "s1"),
        ad("c2", "g4", C1, f"{F} < ( ! ` ( N + 1 ) )"),
        ad("c3", "fnr", C1, f"{F} e. RR"),
        ad("c4", "f1r", C1, "( ! ` ( N + 1 ) ) e. RR"),
        ad("c5", "fmr", C1, f"{FM} e. RR"),
        ("c6", "ltletrd", "c3 c4 c5 c2 c1"),
        ("bwd", "ex", "c6"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

ltfac1 = thm(
    "1ltfac", "one__lt__factorial",
    "The factorial of a nonnegative integer is greater than 1 exactly when "
    "the integer is.  Compare ~ faclt .",
    "N e. NN0", f"( 1 < {F} <-> 1 < N )",
    [
        ("a", "faclt", "", "|- ( ( 1 e. NN /\\ N e. NN0 ) -> "
         f"( ( ! ` 1 ) < {F} <-> 1 < N ) )"),
        ("o", "1nn", ""),
        ("b", "mpan", "o a"),
        ("f", "fac1", ""),
        ("c", "breq1i", "f", f"|- ( ( ! ` 1 ) < {F} <-> 1 < {F} )"),
        ("qed", "bitr3id", "c b"),
    ],
)

faceq1 = thm(
    "faceq1", "factorial__eq__one",
    "The factorial of a nonnegative integer is 1 exactly when the integer "
    "is at most 1.  Compare ~ fac0 and ~ fac1 .",
    "N e. NN0", f"( {F} = 1 <-> N <_ 1 )",
    [
        ("f", "faccl", "", f"|- ( N e. NN0 -> {F} e. NN )"),
        ("ei", "nnle1eq1", "", f"|- ( {F} e. NN -> ( {F} <_ 1 <-> "
         f"{F} = 1 ) )"),
        ("e", "syl", "f ei"),
        ("fr", "nnred", "f"),
        ("i", "id", "", "|- ( N e. NN0 -> N e. NN0 )"),
        ("nr", "nn0red", "i"),
        ("o", "1red", "", "|- ( N e. NN0 -> 1 e. RR )"),
        ("l1", "lenltd", "fr o"),
        ("l2", "lenltd", "nr o"),
        ("g", "1ltfac", "", f"|- ( N e. NN0 -> ( 1 < {F} <-> 1 < N ) )"),
        ("gn", "notbid", "g"),
        ("x1", "bitr3d", "e l1"),
        ("x2", "bitrd", "x1 gn"),
        ("qed", "bitr4d", "x2 l2"),
    ],
)

A3 = "( N e. NN0 /\\ M e. NN0 /\\ 1 < N )"
C3 = f"( {A3} /\\ {F} = {FM} )"

fac11 = thm(
    "fac11", "factorial__inj",
    "The factorial function is one-to-one on the integers greater than 1.  "
    "Compare ~ faclt .",
    A3, f"( {F} = {FM} <-> N = M )",
    [
        ("n", "simp1", "", f"|- ( {A3} -> N e. NN0 )"),
        ("m", "simp2", "", f"|- ( {A3} -> M e. NN0 )"),
        ("h", "simp3", "", f"|- ( {A3} -> 1 < N )"),
        ("nr", "nn0red", "n"),
        ("mr", "nn0red", "m"),
        ("o", "1red", "", f"|- ( {A3} -> 1 e. RR )"),
        ("n1", "ltled", "o nr h"),
        ("nj", "jca", "n n1"),
        ("enn", "elnnnn0c", "", "|- ( N e. NN <-> ( N e. NN0 /\\ 1 <_ N ) )"),
        ("nn", "sylibr", "nj enn"),
        ("fn", "faccld", "n"),
        ("fm", "faccld", "m"),
        ("fnr", "nnred", "fn"),
        ("fmr", "nnred", "fm"),
        ("g1i", "1ltfac", "", f"|- ( N e. NN0 -> ( 1 < {F} <-> 1 < N ) )"),
        ("g1", "syl", "n g1i"),
        ("g2", "mpbird", "h g1"),
        ("ce", "simpr", "", f"|- ( {C3} -> {F} = {FM} )"),
        ad("cg", "g2", C3, f"1 < {F}"),
        ("cg2", "breqtrd", "cg ce"),
        ("g3i", "1ltfac", "", f"|- ( M e. NN0 -> ( 1 < {FM} <-> 1 < M ) )"),
        ad("cm", "m", C3, "M e. NN0"),
        ("g3", "syl", "cm g3i"),
        ("cm1", "mpbid", "cg2 g3"),
        ad("co", "o", C3, "1 e. RR"),
        ad("cmr", "mr", C3, "M e. RR"),
        ("cm2", "ltled", "co cmr cm1"),
        ("cmj", "jca", "cm cm2"),
        ("emm", "elnnnn0c", "", "|- ( M e. NN <-> ( M e. NN0 /\\ 1 <_ M ) )"),
        ("cmn", "sylibr", "cmj emm"),
        ad("cnn", "nn", C3, "N e. NN"),
        ad("cn0", "n", C3, "N e. NN0"),
        ("t1i", "faclt", "", f"|- ( ( N e. NN /\\ M e. NN0 ) -> ( {F} < {FM} "
         "<-> N < M ) )"),
        ("t1", "syl2anc", "cnn cm t1i"),
        ("t2i", "faclt", "", f"|- ( ( M e. NN /\\ N e. NN0 ) -> ( {FM} < {F} "
         "<-> M < N ) )"),
        ("t2", "syl2anc", "cmn cn0 t2i"),
        ("t1n", "notbid", "t1"),
        ("t2n", "notbid", "t2"),
        ("t3", "anbi12d", "t1n t2n"),
        ad("cfnr", "fnr", C3, f"{F} e. RR"),
        ad("cfmr", "fmr", C3, f"{FM} e. RR"),
        ad("cnr", "nr", C3, "N e. RR"),
        ("q1", "lttri3d", "cfnr cfmr"),
        ("q2", "lttri3d", "cnr cmr"),
        ("q3", "3bitr4d", "t3 q1 q2"),
        ("q4", "mpbid", "ce q3"),
        ("fwd", "ex", "q4"),
        ("bw", "fveq2", "", f"|- ( N = M -> {F} = {FM} )"),
        ("bwd", "a1i", "bw", f"|- ( {A3} -> ( N = M -> {F} = {FM} ) )"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

lefac = thm(
    "lefac", "self__le__factorial",
    "A nonnegative integer is at most its factorial.  Compare ~ facubnd .",
    "N e. NN0", f"N <_ {F}",
    [
        ("i", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("nr", "nnred", "i"),
        ("m1i", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("f", "faccld", "m1i"),
        ("fr", "nnred", "f"),
        ("fg", "nnge1d", "f"),
        ("n0", "nnnn0d", "i"),
        ("z", "nn0ge0d", "n0"),
        ("le", "lemulge12d", "nr fr z fg"),
        ("e", "facnn2", "", f"|- ( N e. NN -> {F} = "
         "( ( ! ` ( N - 1 ) ) x. N ) )"),
        ("nn", "breqtrrd", "le e"),
        ("f0", "fac0", ""),
        ("z1", "0le1", ""),
        ("z2", "breqtrri", "z1 f0", "|- 0 <_ ( ! ` 0 )"),
        ("q", "id", "", "|- ( N = 0 -> N = 0 )"),
        ("qf", "fveq2", "", f"|- ( N = 0 -> {F} = ( ! ` 0 ) )"),
        ("qb", "breq12d", "q qf", f"|- ( N = 0 -> ( N <_ {F} <-> 0 <_ ( ! ` 0 ) ) )"),
        ("ze", "mpbiri", "z2 qb"),
        ("j", "jaoi", "nn ze"),
        ("en", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("qed", "sylbi", "en j"),
    ],
)

U3 = "N e. ( ZZ>= ` 3 )"
FN1 = "( ! ` ( N - 1 ) )"

ltfac = thm(
    "ltfac", "lt__factorial__self",
    "An integer greater than 2 is less than its factorial.  Compare "
    "~ lefac .",
    U3, f"N < {F}",
    [
        ("i", "id", "", f"|- ( {U3} -> {U3} )"),
        ("t", "3nn", ""),
        ("nni", "eluznn", "", f"|- ( ( 3 e. NN /\\ {U3} ) -> N e. NN )"),
        ("n", "mpan", "t nni"),
        ("np", "nnrpd", "n"),
        ("p3", "2p1e3", ""),
        ("u", "fveq2i", "p3", "|- ( ZZ>= ` ( 2 + 1 ) ) = ( ZZ>= ` 3 )"),
        ("a2", "eleqtrrdi", "i u"),
        ("z2", "2z", ""),
        ("m2i", "eluzp1m1", "", "|- ( ( 2 e. ZZ /\\ N e. ( ZZ>= ` ( 2 + 1 ) "
         ") ) -> ( N - 1 ) e. ( ZZ>= ` 2 ) )"),
        ("m2", "mpan", "z2 m2i"),
        ("m3", "syl", "a2 m2"),
        ("gi", "eluz2gt1", "", "|- ( ( N - 1 ) e. ( ZZ>= ` 2 ) -> "
         "1 < ( N - 1 ) )"),
        ("g", "syl", "m3 gi"),
        ("m1i", "nnm1nn0", "", "|- ( N e. NN -> ( N - 1 ) e. NN0 )"),
        ("m1", "syl", "n m1i"),
        ("h", "1ltfac", "", f"|- ( ( N - 1 ) e. NN0 -> ( 1 < {FN1} <-> "
         "1 < ( N - 1 ) ) )"),
        ("h2", "syl", "m1 h"),
        ("h3", "mpbird", "g h2"),
        ("f", "faccld", "m1"),
        ("fr", "nnred", "f"),
        ("l", "ltmulgt11d", "fr np"),
        ("l2", "mpbid", "h3 l"),
        ("ei", "facnn2", "", f"|- ( N e. NN -> {F} = ( {FN1} x. N ) )"),
        ("e2", "syl", "n ei"),
        ("nc", "nncnd", "n"),
        ("fc", "nncnd", "f"),
        ("e3", "mulcomd", "nc fc"),
        ("e4", "eqtr4d", "e3 e2"),
        ("qed", "breqtrd", "l2 e4"),
    ],
)

A7 = "( M e. NN0 /\\ N e. NN )"
PW = "( ( N + 1 ) ^ M )"

addfacle = thm(
    "addfacle", "add__factorial__le__factorial__add",
    "Adding a nonnegative integer to the factorial of a positive integer "
    "gives at most the factorial of the sum.  Compare ~ faclbnd6 .",
    A7, f"( M + {F} ) <_ ( ! ` ( M + N ) )",
    [
        ("m", "simpl", "", f"|- ( {A7} -> M e. NN0 )"),
        ("n", "simpr", "", f"|- ( {A7} -> N e. NN )"),
        ("n0", "nnnn0d", "n"),
        ("mr", "nn0red", "m"),
        ("nr", "nnred", "n"),
        ("f", "faccld", "n0"),
        ("fr", "nnred", "f"),
        ("fg", "nnge1d", "f"),
        ("m0", "nn0ge0d", "m"),
        ("a1", "lemulge12d", "mr fr m0 fg"),
        ("fm", "remulcld", "fr mr"),
        ("a2", "leadd1d", "mr fm fr"),
        ("a3", "mpbid", "a1 a2"),
        ("fc", "nncnd", "f"),
        ("mc", "nn0cnd", "m"),
        ("oc", "1cnd", "", f"|- ( {A7} -> 1 e. CC )"),
        ("d1", "adddid", "fc mc oc"),
        ("d2", "mulridd", "fc"),
        ("d3", "oveq2d", "d2", f"|- ( {A7} -> ( ( {F} x. M ) + "
         f"( {F} x. 1 ) ) = ( ( {F} x. M ) + {F} ) )"),
        ("d4", "eqtrd", "d1 d3"),
        ("a4", "breqtrrd", "a3 d4"),
        ("ng", "nnge1d", "n"),
        ("b1", "lemulge12d", "mr nr m0 ng"),
        ("nm", "remulcld", "nr mr"),
        ("o", "1red", "", f"|- ( {A7} -> 1 e. RR )"),
        ("b2", "leadd1d", "mr nm o"),
        ("b3", "mpbid", "b1 b2"),
        ("z", "0red", "", f"|- ( {A7} -> 0 e. RR )"),
        ("ng0", "nn0ge0d", "n0"),
        ("nq", "neg1rr", ""),
        ("nqa", "a1i", "nq", f"|- ( {A7} -> -u 1 e. RR )"),
        ("lq", "neg1lt0", ""),
        ("lqa", "a1i", "lq", f"|- ( {A7} -> -u 1 < 0 )"),
        ("b4", "ltletrd", "nqa z nr lqa ng0"),
        ("b5", "ltled", "nqa nr b4"),
        ("bi", "bernneq", "", "|- ( ( N e. RR /\\ M e. NN0 /\\ -u 1 <_ N ) "
         "-> ( 1 + ( N x. M ) ) <_ ( ( 1 + N ) ^ M ) )"),
        ("b6", "syl3anc", "nr m b5 bi"),
        ("nmc", "recnd", "nm"),
        ("nc", "nncnd", "n"),
        ("c1", "addcomd", "oc nmc"),
        ("c2", "addcomd", "oc nc"),
        ("c3", "oveq1d", "c2", f"|- ( {A7} -> ( ( 1 + N ) ^ M ) = {PW} )"),
        ("b7", "3brtr3d", "b6 c1 c3"),
        ("n1r", "readdcld", "nr o"),
        ("pw", "reexpcld", "n1r m"),
        ("m1r", "readdcld", "mr o"),
        ("nm1r", "readdcld", "nm o"),
        ("b8", "letrd", "m1r nm1r pw b3 b7"),
        ("fn0", "nnnn0d", "f"),
        ("f0", "nn0ge0d", "fn0"),
        ("b9", "lemul2ad", "m1r pw fr f0 b8"),
        ("li", "faclbnd6", "", f"|- ( ( N e. NN0 /\\ M e. NN0 ) -> "
         f"( {F} x. {PW} ) <_ ( ! ` ( N + M ) ) )"),
        ("l", "syl2anc", "n0 m li"),
        ("e1", "addcomd", "nc mc"),
        ("e2", "fveq2d", "e1", f"|- ( {A7} -> ( ! ` ( N + M ) ) = "
         "( ! ` ( M + N ) ) )"),
        ("l2", "breqtrd", "l e2"),
        ("mf", "readdcld", "mr fr"),
        ("fm1", "remulcld", "fr m1r"),
        ("fpw", "remulcld", "fr pw"),
        ("mn", "nn0addcld", "m n0"),
        ("fmn", "faccld", "mn"),
        ("fmnr", "nnred", "fmn"),
        ("r1", "letrd", "mf fm1 fpw a4 b9"),
        ("qed", "letrd", "mf fpw fmnr r1 l2"),
    ],
)

A8 = "( N e. NN0 /\\ M e. ( ZZ>= ` N ) )"
K8 = "( M - N )"

faclbnd7 = thm(
    "faclbnd7", "factorial__mul__pow__sub__le__factorial",
    "A lower bound for the factorial of ` M ` in terms of the factorial of "
    "a smaller ` N ` .  Compare ~ faclbnd6 .",
    A8, f"( {F} x. ( N ^ {K8} ) ) <_ {FM}",
    [
        ("n", "simpl", "", f"|- ( {A8} -> N e. NN0 )"),
        ("u", "simpr", "", f"|- ( {A8} -> M e. ( ZZ>= ` N ) )"),
        ("ki", "uznn0sub", "", f"|- ( M e. ( ZZ>= ` N ) -> {K8} e. NN0 )"),
        ("k", "syl", "u ki"),
        ("li", "faclbnd6", "", f"|- ( ( N e. NN0 /\\ {K8} e. NN0 ) -> "
         f"( {F} x. ( ( N + 1 ) ^ {K8} ) ) <_ ( ! ` ( N + {K8} ) ) )"),
        ("l", "syl2anc", "n k li"),
        ("nc", "nn0cnd", "n"),
        ("mzi", "eluzelz", "", "|- ( M e. ( ZZ>= ` N ) -> M e. ZZ )"),
        ("mz", "syl", "u mzi"),
        ("mc", "zcnd", "mz"),
        ("e", "pncan3d", "nc mc"),
        ("e2", "fveq2d", "e", f"|- ( {A8} -> ( ! ` ( N + {K8} ) ) = {FM} )"),
        ("l2", "breqtrd", "l e2"),
        ("nr", "nn0red", "n"),
        ("o", "1red", "", f"|- ( {A8} -> 1 e. RR )"),
        ("n1r", "readdcld", "nr o"),
        ("n0", "nn0ge0d", "n"),
        ("lt", "ltp1d", "nr"),
        ("le", "ltled", "nr n1r lt"),
        ("p", "leexp1ad", "nr n1r k n0 le"),
        ("f", "faccld", "n"),
        ("fr", "nnred", "f"),
        ("fn0", "nnnn0d", "f"),
        ("f0", "nn0ge0d", "fn0"),
        ("pa", "reexpcld", "nr k"),
        ("pb", "reexpcld", "n1r k"),
        ("q", "lemul2ad", "pa pb fr f0 p"),
        ("fpa", "remulcld", "fr pa"),
        ("fpb", "remulcld", "fr pb"),
        ("mi", "eluznn0", "", f"|- ( {A8} -> M e. NN0 )"),
        ("fm", "faccld", "mi"),
        ("fmr", "nnred", "fm"),
        ("qed", "letrd", "fpa fpb fmr q l2"),
    ],
)

T2 = "( ! ` ( 2 x. N ) )"

faclbnd8 = thm(
    "faclbnd8", "two__pow__mul__factorial__le__factorial__two__mul",
    "A lower bound for the factorial of an even number.  Compare "
    "~ faclbnd6 and ~ bcctr .",
    "N e. NN0", f"( ( 2 ^ N ) x. {F} ) <_ {T2}",
    [
        ("i", "id", "", "|- ( N e. NN -> N e. NN )"),
        ("n0", "nnnn0d", "i"),
        ("nr", "nnred", "i"),
        ("ng", "nnge1d", "i"),
        ("o", "1red", "", "|- ( N e. NN -> 1 e. RR )"),
        ("l1", "leadd1d", "o nr o"),
        ("l2", "mpbid", "ng l1"),
        ("p2", "1p1e2", ""),
        ("l3", "eqbrtrrid", "p2 l2"),
        ("t", "2re", ""),
        ("ta", "a1i", "t", "|- ( N e. NN -> 2 e. RR )"),
        ("t0", "0le2", ""),
        ("t0a", "a1i", "t0", "|- ( N e. NN -> 0 <_ 2 )"),
        ("n1r", "readdcld", "nr o"),
        ("p", "leexp1ad", "ta n1r n0 t0a l3"),
        ("f", "faccld", "n0"),
        ("fr", "nnred", "f"),
        ("fn0", "nnnn0d", "f"),
        ("f0", "nn0ge0d", "fn0"),
        ("pa", "reexpcld", "ta n0"),
        ("pb", "reexpcld", "n1r n0"),
        ("q", "lemul2ad", "pa pb fr f0 p"),
        ("li", "faclbnd6", "", "|- ( ( N e. NN0 /\\ N e. NN0 ) -> "
         f"( {F} x. ( ( N + 1 ) ^ N ) ) <_ ( ! ` ( N + N ) ) )"),
        ("l", "syl2anc", "n0 n0 li"),
        ("nc", "nncnd", "i"),
        ("e", "2timesd", "nc"),
        ("e2", "fveq2d", "e", f"|- ( N e. NN -> {T2} = ( ! ` ( N + N ) ) )"),
        ("l4", "breqtrrd", "l e2"),
        ("pac", "recnd", "pa"),
        ("fc", "nncnd", "f"),
        ("c", "mulcomd", "pac fc"),
        ("q2", "eqbrtrd", "c q"),
        ("fpb", "remulcld", "fr pb"),
        ("x", "remulcld", "pa fr"),
        ("t2", "2nn0", ""),
        ("t2a", "a1i", "t2", "|- ( N e. NN -> 2 e. NN0 )"),
        ("tn", "nn0mulcld", "t2a n0"),
        ("ft", "faccld", "tn"),
        ("ftr", "nnred", "ft"),
        ("nn", "letrd", "x fpb ftr q2 l4"),
        ("z1", "2cn", ""),
        ("z2i", "exp0", "", "|- ( 2 e. CC -> ( 2 ^ 0 ) = 1 )"),
        ("z2", "ax-mp", "z1 z2i"),
        ("z3", "fac0", ""),
        ("z4", "oveq12i", "z2 z3",
         "|- ( ( 2 ^ 0 ) x. ( ! ` 0 ) ) = ( 1 x. 1 )"),
        ("z5", "1t1e1", ""),
        ("z6", "eqtri", "z4 z5"),
        ("z7", "2t0e0", ""),
        ("z8", "fveq2i", "z7", "|- ( ! ` ( 2 x. 0 ) ) = ( ! ` 0 )"),
        ("z9", "eqtri", "z8 z3"),
        ("za", "1le1", ""),
        ("zb", "3brtr4i", "za z6 z9"),
        ("q1", "oveq2", "", "|- ( N = 0 -> ( 2 ^ N ) = ( 2 ^ 0 ) )"),
        ("q2z", "fveq2", "", f"|- ( N = 0 -> {F} = ( ! ` 0 ) )"),
        ("q3", "oveq12d", "q1 q2z", f"|- ( N = 0 -> ( ( 2 ^ N ) x. {F} ) = "
         "( ( 2 ^ 0 ) x. ( ! ` 0 ) ) )"),
        ("q4", "oveq2", "", "|- ( N = 0 -> ( 2 x. N ) = ( 2 x. 0 ) )"),
        ("q5", "fveq2d", "q4", f"|- ( N = 0 -> {T2} = ( ! ` ( 2 x. 0 ) ) )"),
        ("q6", "breq12d", "q3 q5", f"|- ( N = 0 -> ( ( ( 2 ^ N ) x. {F} ) <_ {T2} <-> ( ( 2 ^ 0 ) x. ( ! ` 0 ) ) <_ ( ! ` ( 2 x. 0 ) ) ) )"),
        ("ze", "mpbiri", "zb q6"),
        ("j", "jaoi", "nn ze"),
        ("en", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("qed", "sylbi", "en j"),
    ],
)

ALL = [faclt, ltfac1, faceq1, fac11, lefac, ltfac, addfacle, faclbnd7,
       faclbnd8]
