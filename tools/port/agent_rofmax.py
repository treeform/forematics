"""Maximum, minimum and absolute value of real numbers, second pass."""
AUTHOR = "opus"
MFLD = "Mathlib.Algebra.Order.Field.Basic"
MRING = "Mathlib.Algebra.Order.Ring.Unbundled.Basic"
MRABS = "Mathlib.Algebra.Order.Ring.Abs"
MGRP = "Mathlib.Algebra.Order.Group.MinMax"
MGABS = "Mathlib.Algebra.Order.Group.Unbundled.Abs"
MABS = "Mathlib.Algebra.Order.Group.Abs"
MMIN = "Mathlib.Order.MinMax"
MLIN = "Mathlib.Order.Defs.LinearOrder"

MAX = "if ( A <_ B , B , A )"
MIN = "if ( A <_ B , A , B )"
LE = "A <_ B"


def h(var, cls="RR"):
    """Returns a deduction form membership hypothesis."""
    return f"|- ( ph -> {var} e. {cls} )"


AB = [("a", h("A")), ("b", h("B"))]
ABC = AB + [("c", h("C"))]
ABCD = ABC + [("d", h("D"))]


def thm(label, lean, module, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def ctx(cond, name, hyp, stmt):
    """Returns an ` adantr ` step in the context of a case split."""
    return (name, "adantr", hyp, f"|- ( ( ph /\\ {cond} ) -> {stmt} )")


def bound(name, lab, x, y, hx, hy, stmt):
    """Returns steps applying a closed two-variable bound in deduction form."""
    return [
        (name + "i", lab, "", f"|- ( ( {x} e. RR /\\ {y} e. RR ) -> {stmt} )"),
        (name, "syl2anc", f"{hx} {hy} {name}i"),
    ]


NC = "-u A <_ -u B"
minnegd = thm(
    "minnegd", "min__neg__neg", MGRP,
    "The minimum of the negatives of two reals is the negative of their "
    "maximum.  Compare ~ maxnegd .",
    AB,
    f"|- ( ph -> if ( {NC} , -u A , -u B ) = -u {MAX} )",
    [
        ("t1", "simpr", "", f"|- ( ( ph /\\ {NC} ) -> {NC} )"),
        ctx(NC, "at", "a", "A e. RR"),
        ctx(NC, "bt", "b", "B e. RR"),
        ("t2", "lenegd", "bt at"),
        ("t3", "mpbird", "t1 t2"),
        ("ax", "rexrd", "at"),
        ("bx", "rexrd", "bt"),
        ("t4", "xrmaxeq", "", "|- ( ( A e. RR* /\\ B e. RR* /\\ B <_ A ) "
         f"-> {MAX} = A )"),
        ("t5", "syl3anc", "ax bx t3 t4"),
        ("t6", "negeqd", "t5"),
        ("t7", "eqcomd", "t6"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {NC} ) -> -. {NC} )"),
        ctx("-. " + NC, "af", "a", "A e. RR"),
        ctx("-. " + NC, "bf", "b", "B e. RR"),
        ("am", "renegcld", "af"),
        ("bm", "renegcld", "bf"),
        ("f2", "ltnled", "bm am"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltnegd", "af bf"),
        ("f5", "mpbird", "f3 f4"),
        ("f6", "ltled", "af bf f5"),
        ("f7", "iftrued", "f6", f"|- ( ( ph /\\ -. {NC} ) -> {MAX} = B )"),
        ("f8", "negeqd", "f7"),
        ("f9", "eqcomd", "f8"),
        ("s", "ifeqda", "t7 f9"),
    ],
)


def maxop(label, lean, module, keep, op, mono, text, pos=False):
    """Returns the theorem moving ` op C ` out of a maximum or minimum.

    ` mono ` is the deduction ` ( A <_ B <-> ( A op C ) <_ ( B op C ) ) `;
    with ` pos ` the hypotheses also give ` 0 < C `.
    """
    big, small = ("B", "A") if keep == "max" else ("A", "B")
    inner = f"if ( A <_ B , {big} , {small} )"
    hyps = ABC + ([("p", "|- ( ph -> 0 < C )")] if pos else [])
    first = [("cr", "elrpd", "c p"), ("s1", mono, "a b cr")] if pos else [
        ("s1", mono, "a b c")]
    return thm(
        label, lean, module, text, hyps,
        f"|- ( ph -> if ( ( A {op} C ) <_ ( B {op} C ) , ( {big} {op} C ) , "
        f"( {small} {op} C ) ) = ( {inner} {op} C ) )",
        first + [
            ("s2", "ifbid", "s1",
             f"|- ( ph -> if ( A <_ B , ( {big} {op} C ) , "
             f"( {small} {op} C ) ) = if ( ( A {op} C ) <_ ( B {op} C ) , "
             f"( {big} {op} C ) , ( {small} {op} C ) ) )"),
            ("s3", "ovif", "",
             f"|- ( {inner} {op} C ) = if ( A <_ B , ( {big} {op} C ) , "
             f"( {small} {op} C ) )"),
            ("s4", "a1i", "s3",
             f"|- ( ph -> ( {inner} {op} C ) = if ( A <_ B , "
             f"( {big} {op} C ) , ( {small} {op} C ) ) )"),
            ("s5", "eqtr2d", "s4 s2"),
        ],
    )


maxsub1d = maxop(
    "maxsub1d", "max__sub__sub__right", MGRP, "max", "-", "lesub1d",
    "Subtracting the same real from two reals subtracts it from their "
    "maximum.  Compare ~ maxadd1d .",
)
minsub1d = maxop(
    "minsub1d", "min__sub__sub__right", MGRP, "min", "-", "lesub1d",
    "Subtracting the same real from two reals subtracts it from their "
    "minimum.  Compare ~ minadd1d .",
)
maxdiv1d = maxop(
    "maxdiv1d", "max__div__div__right", MFLD, "max", "/", "lediv1d",
    "Dividing two reals by the same positive real divides their maximum.  "
    "Mathlib allows ` C = 0 ` , which needs its convention for division by "
    "zero.  Compare ~ maxmul1d .",
    pos=True,
)
mindiv1d = maxop(
    "mindiv1d", "min__div__div__right", MFLD, "min", "/", "lediv1d",
    "Dividing two reals by the same positive real divides their minimum.  "
    "Mathlib allows ` C = 0 ` , which needs its convention for division by "
    "zero.  Compare ~ maxdiv1d .",
    pos=True,
)

MC = "if ( ( A x. C ) <_ ( B x. C ) , ( A x. C ) , ( B x. C ) )"
minmul1d = thm(
    "minmul1d", "min__mul__of__nonneg", MRING,
    "Multiplying the minimum of two reals by a nonnegative real gives the "
    "minimum of the products.  Compare ~ maxmul1d .",
    ABC + [("p", "|- ( ph -> 0 <_ C )")],
    f"|- ( ph -> ( {MIN} x. C ) = {MC} )",
    [
        ("s1", "ovif", "", f"|- ( {MIN} x. C ) = "
         "if ( A <_ B , ( A x. C ) , ( B x. C ) )"),
        ("s2", "a1i", "s1", f"|- ( ph -> ( {MIN} x. C ) = "
         "if ( A <_ B , ( A x. C ) , ( B x. C ) ) )"),
        ("t1", "simpr", "", f"|- ( ( ph /\\ {LE} ) -> {LE} )"),
        ctx(LE, "at", "a", "A e. RR"),
        ctx(LE, "bt", "b", "B e. RR"),
        ctx(LE, "ct", "c", "C e. RR"),
        ctx(LE, "pt", "p", "0 <_ C"),
        ("t2", "lemul1ad", "at bt ct pt t1"),
        ("t3", "iftrued", "t2", f"|- ( ( ph /\\ {LE} ) -> {MC} = "
         "( A x. C ) )"),
        ("t4", "eqcomd", "t3"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {LE} ) -> -. {LE} )"),
        ctx("-. " + LE, "af", "a", "A e. RR"),
        ctx("-. " + LE, "bf", "b", "B e. RR"),
        ctx("-. " + LE, "cf", "c", "C e. RR"),
        ctx("-. " + LE, "pf", "p", "0 <_ C"),
        ("f2", "ltnled", "bf af"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltled", "bf af f3"),
        ("f5", "lemul1ad", "bf af cf pf f4"),
        ("acr", "remulcld", "af cf"),
        ("bcr", "remulcld", "bf cf"),
        ("acx", "rexrd", "acr"),
        ("bcx", "rexrd", "bcr"),
        ("f6", "xrmineq", "", "|- ( ( ( A x. C ) e. RR* /\\ "
         "( B x. C ) e. RR* /\\ ( B x. C ) <_ ( A x. C ) ) -> "
         f"{MC} = ( B x. C ) )"),
        ("f7", "syl3anc", "acx bcx f5 f6"),
        ("f8", "eqcomd", "f7"),
        ("s3", "ifeqda", "t4 f8"),
        ("s4", "eqtrd", "s2 s3"),
    ],
)


def sqone(label, lean, rel, left, text):
    """Returns the comparison of a square with one through |A|."""
    base = "sqabsled" if rel == "<_" else "sqabsltd"
    if left:
        concl = (f"|- ( ph -> ( 1 {rel} ( A ^ 2 ) <-> "
                 f"1 {rel} ( abs ` A ) ) )")
        mid = [
            ("s1", base, "o a"),
            ("s2", "breq1d", "e1",
             f"|- ( ph -> ( ( 1 ^ 2 ) {rel} ( A ^ 2 ) <-> "
             f"1 {rel} ( A ^ 2 ) ) )"),
            ("s3", "breq1d", "e2", f"|- ( ph -> ( ( abs ` 1 ) {rel} "
             f"( abs ` A ) <-> 1 {rel} ( abs ` A ) ) )"),
        ]
    else:
        concl = (f"|- ( ph -> ( ( A ^ 2 ) {rel} 1 <-> "
                 f"( abs ` A ) {rel} 1 ) )")
        mid = [
            ("s1", base, "a o"),
            ("s2", "breq2d", "e1",
             f"|- ( ph -> ( ( A ^ 2 ) {rel} ( 1 ^ 2 ) <-> "
             f"( A ^ 2 ) {rel} 1 ) )"),
            ("s3", "breq2d", "e2", f"|- ( ph -> ( ( abs ` A ) {rel} "
             f"( abs ` 1 ) <-> ( abs ` A ) {rel} 1 ) )"),
        ]
    return thm(
        label, lean, MRABS, text, [("a", h("A"))], concl,
        [
            ("o", "1red", "", "|- ( ph -> 1 e. RR )"),
            ("q1", "sq1", "", "|- ( 1 ^ 2 ) = 1"),
            ("e1", "a1i", "q1", "|- ( ph -> ( 1 ^ 2 ) = 1 )"),
            ("q2", "abs1", "", "|- ( abs ` 1 ) = 1"),
            ("e2", "a1i", "q2", "|- ( ph -> ( abs ` 1 ) = 1 )"),
        ] + mid + [("s4", "3bitr3d", "s1 s2 s3")],
    )


sqabslt1d = sqone(
    "sqabslt1d", "sq__lt__one__iff__abs__lt__one", "<", False,
    "The square of a real is less than one exactly when its absolute value "
    "is less than one.  Compare ~ sqabsle1d .",
)
sqabsge1d = sqone(
    "sqabsge1d", "one__le__sq__iff__one__le__abs", "<_", True,
    "The square of a real is at least one exactly when its absolute value "
    "is at least one.  Compare ~ sqabsle1d .",
)
sqabsgt1d = sqone(
    "sqabsgt1d", "one__lt__sq__iff__one__lt__abs", "<", True,
    "The square of a real is greater than one exactly when its absolute "
    "value is greater than one.  Compare ~ sqabslt1d .",
)

D1 = "( abs ` ( A - C ) )"
D2 = "( abs ` ( B - D ) )"
M = f"if ( {D1} <_ {D2} , {D2} , {D1} )"


def gap(n, p, hp, q, hq, dle, dr, km):
    """Returns steps proving ` p <_ ( q + M ) ` from ` ( p - q ) <_ d ` and
    ` d <_ M `; the result is step n + "5" and ` ( q + M ) ` is n + "6r"."""
    return [
        (n + "1", "lesubadd2d", f"{hp} {hq} {dr}"),
        (n + "2", "mpbid", f"{dle} {n}1"),
        (n + "3", "leadd2d", f"{dr} mr {hq}"),
        (n + "4", "mpbid", f"{km} {n}3"),
        (n + "5r", "readdcld", f"{hq} {dr}"),
        (n + "6r", "readdcld", f"{hq} mr"),
        (n + "5", "letrd", f"{hp} {n}5r {n}6r {n}2 {n}4"),
    ]


def gaps():
    """Returns the common steps of the two four-variable distance bounds."""
    return [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("cc", "recnd", "c"),
        ("dc", "recnd", "d"),
        ("e1r", "resubcld", "a c"),
        ("e1c", "recnd", "e1r"),
        ("d1r", "abscld", "e1c"),
        ("e2r", "resubcld", "b d"),
        ("e2c", "recnd", "e2r"),
        ("d2r", "abscld", "e2c"),
        ("mr", "ifcld", "d2r d1r", f"|- ( ph -> {M} e. RR )"),
    ] + bound("k1", "max1", D1, D2, "d1r", "d2r", f"{D1} <_ {M}") + bound(
        "k2", "max2", D1, D2, "d1r", "d2r", f"{D2} <_ {M}") + [
        ("p1", "leabsd", "e1r"),
        ("p2", "leabsd", "e2r"),
        ("f1r", "resubcld", "c a"),
        ("q1a", "leabsd", "f1r"),
        ("q1b", "abssubd", "cc ac"),
        ("q1", "breqtrd", "q1a q1b"),
        ("f2r", "resubcld", "d b"),
        ("q2a", "leabsd", "f2r"),
        ("q2b", "abssubd", "dc bc"),
        ("q2", "breqtrd", "q2a q2b"),
    ] + gap("ha", "A", "a", "C", "c", "p1", "d1r", "k1") + gap(
        "hb", "B", "b", "D", "d", "p2", "d2r", "k2") + gap(
        "hc", "C", "c", "A", "a", "q1", "d1r", "k1") + gap(
        "hd", "D", "d", "B", "b", "q2", "d2r", "k2")


XM = MAX
YM = "if ( C <_ D , D , C )"
absmax2difled = thm(
    "absmax2difled", "abs__max__sub__max__le__max", MGRP,
    "The distance between two maxima is at most the larger of the "
    "distances between their arguments.  Compare ~ absmaxdifled .",
    ABCD,
    f"|- ( ph -> ( abs ` ( {XM} - {YM} ) ) <_ "
    f"if ( {D1} <_ {D2} , {D2} , {D1} ) )",
    gaps() + [
        ("xr", "ifcld", "b a", f"|- ( ph -> {XM} e. RR )"),
        ("yr", "ifcld", "d c", f"|- ( ph -> {YM} e. RR )"),
        ("ymr", "readdcld", "yr mr"),
        ("xmr", "readdcld", "xr mr"),
    ]
    + bound("ua", "max1", "C", "D", "c", "d", f"C <_ {YM}")
    + bound("ub", "max2", "C", "D", "c", "d", f"D <_ {YM}")
    + [
        ("uc", "leadd1d", "c yr mr"),
        ("ud", "mpbid", "ua uc"),
        ("ue", "leadd1d", "d yr mr"),
        ("uf", "mpbid", "ub ue"),
        ("ug", "letrd", "a ha6r ymr ha5 ud"),
        ("uh", "letrd", "b hb6r ymr hb5 uf"),
        ("ui", "maxle", "",
         f"|- ( ( A e. RR /\\ B e. RR /\\ ( {YM} + {M} ) e. RR ) -> "
         f"( {XM} <_ ( {YM} + {M} ) <-> ( A <_ ( {YM} + {M} ) /\\ "
         f"B <_ ( {YM} + {M} ) ) ) )"),
        ("uj", "syl3anc", "a b ymr ui"),
        ("uk", "mpbir2and", "ug uh uj"),
    ]
    + bound("va", "max1", "A", "B", "a", "b", f"A <_ {XM}")
    + bound("vb", "max2", "A", "B", "a", "b", f"B <_ {XM}")
    + [
        ("vc", "leadd1d", "a xr mr"),
        ("vd", "mpbid", "va vc"),
        ("ve", "leadd1d", "b xr mr"),
        ("vf", "mpbid", "vb ve"),
        ("vg", "letrd", "c hc6r xmr hc5 vd"),
        ("vh", "letrd", "d hd6r xmr hd5 vf"),
        ("vi", "maxle", "",
         f"|- ( ( C e. RR /\\ D e. RR /\\ ( {XM} + {M} ) e. RR ) -> "
         f"( {YM} <_ ( {XM} + {M} ) <-> ( C <_ ( {XM} + {M} ) /\\ "
         f"D <_ ( {XM} + {M} ) ) ) )"),
        ("vj", "syl3anc", "c d xmr vi"),
        ("vk", "mpbir2and", "vg vh vj"),
        ("z1", "lesubaddd", "yr mr xr"),
        ("z2", "mpbird", "vk z1"),
        ("z3", "absdifled", "xr yr mr"),
        ("z4", "mpbir2and", "z2 uk z3"),
    ],
)

XN = MIN
YN = "if ( C <_ D , C , D )"


def minside(n, x, hx, p, hp, q, hq, r, hr, s, hs, hgr, hgs, y, hy):
    """Returns steps proving ` ( X - M ) <_ Y ` for ` X = min ( p , q ) ` and
    ` Y = min ( r , s ) `, given ` p <_ ( r + M ) ` (step hgr + "5") and
    ` q <_ ( s + M ) ` (step hgs + "5")."""
    xm = f"( {x} - {M} )"
    return bound(n + "a", "min1", p, q, hp, hq, f"{x} <_ {p}") + bound(
        n + "b", "min2", p, q, hp, hq, f"{x} <_ {q}") + [
        (n + "c", "letrd", f"{hx} {hp} {hgr}6r {n}a {hgr}5"),
        (n + "d", "letrd", f"{hx} {hq} {hgs}6r {n}b {hgs}5"),
        (n + "e", "lesubaddd", f"{hx} mr {hr}"),
        (n + "f", "mpbird", f"{n}c {n}e"),
        (n + "g", "lesubaddd", f"{hx} mr {hs}"),
        (n + "h", "mpbird", f"{n}d {n}g"),
        (n + "m", "resubcld", f"{hx} mr"),
        (n + "i", "lemin", "",
         f"|- ( ( {xm} e. RR /\\ {r} e. RR /\\ {s} e. RR ) -> "
         f"( {xm} <_ {y} <-> ( {xm} <_ {r} /\\ {xm} <_ {s} ) ) )"),
        (n + "j", "syl3anc", f"{n}m {hr} {hs} {n}i"),
        (n + "k", "mpbir2and", f"{n}f {n}h {n}j"),
    ]


absmin2difled = thm(
    "absmin2difled", "abs__min__sub__min__le__max", MGRP,
    "The distance between two minima is at most the larger of the "
    "distances between their arguments.  Compare ~ absmax2difled .",
    ABCD,
    f"|- ( ph -> ( abs ` ( {XN} - {YN} ) ) <_ "
    f"if ( {D1} <_ {D2} , {D2} , {D1} ) )",
    gaps() + [
        ("xr", "ifcld", "a b", f"|- ( ph -> {XN} e. RR )"),
        ("yr", "ifcld", "c d", f"|- ( ph -> {YN} e. RR )"),
    ]
    + minside("u", XN, "xr", "A", "a", "B", "b", "C", "c", "D", "d",
              "ha", "hb", YN, "yr")
    + minside("v", YN, "yr", "C", "c", "D", "d", "A", "a", "B", "b",
              "hc", "hd", XN, "xr")
    + [
        ("z1", "lesubaddd", "xr mr yr"),
        ("z2", "mpbid", "uk z1"),
        ("z3", "absdifled", "xr yr mr"),
        ("z4", "mpbir2and", "vk z2 z3"),
    ],
)

maxcomd = thm(
    "maxcomd", "max__comm", MLIN,
    "The maximum of two reals is commutative.",
    AB,
    f"|- ( ph -> {MAX} = if ( B <_ A , A , B ) )",
    [
        ("t1", "simpr", "", f"|- ( ( ph /\\ {LE} ) -> {LE} )"),
        ctx(LE, "at", "a", "A e. RR"),
        ctx(LE, "bt", "b", "B e. RR"),
        ("ax", "rexrd", "at"),
        ("bx", "rexrd", "bt"),
        ("t2", "xrmaxeq", "", "|- ( ( B e. RR* /\\ A e. RR* /\\ A <_ B ) "
         "-> if ( B <_ A , A , B ) = B )"),
        ("t3", "syl3anc", "bx ax t1 t2"),
        ("t4", "eqcomd", "t3"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {LE} ) -> -. {LE} )"),
        ctx("-. " + LE, "af", "a", "A e. RR"),
        ctx("-. " + LE, "bf", "b", "B e. RR"),
        ("f2", "ltnled", "bf af"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltled", "bf af f3"),
        ("f5", "iftrued", "f4",
         f"|- ( ( ph /\\ -. {LE} ) -> if ( B <_ A , A , B ) = A )"),
        ("f6", "eqcomd", "f5"),
        ("s", "ifeqda", "t4 f6"),
    ],
)

mincomd = thm(
    "mincomd", "min__comm", MLIN,
    "The minimum of two reals is commutative.",
    AB,
    f"|- ( ph -> {MIN} = if ( B <_ A , B , A ) )",
    [
        ("t1", "simpr", "", f"|- ( ( ph /\\ {LE} ) -> {LE} )"),
        ctx(LE, "at", "a", "A e. RR"),
        ctx(LE, "bt", "b", "B e. RR"),
        ("ax", "rexrd", "at"),
        ("bx", "rexrd", "bt"),
        ("t2", "xrmineq", "", "|- ( ( B e. RR* /\\ A e. RR* /\\ A <_ B ) "
         "-> if ( B <_ A , B , A ) = A )"),
        ("t3", "syl3anc", "bx ax t1 t2"),
        ("t4", "eqcomd", "t3"),
        ("f1", "simpr", "", f"|- ( ( ph /\\ -. {LE} ) -> -. {LE} )"),
        ctx("-. " + LE, "af", "a", "A e. RR"),
        ctx("-. " + LE, "bf", "b", "B e. RR"),
        ("f2", "ltnled", "bf af"),
        ("f3", "mpbird", "f1 f2"),
        ("f4", "ltled", "bf af f3"),
        ("f5", "iftrued", "f4",
         f"|- ( ( ph /\\ -. {LE} ) -> if ( B <_ A , B , A ) = B )"),
        ("f6", "eqcomd", "f5"),
        ("s", "ifeqda", "t4 f6"),
    ],
)


def orform(label, lean, text, kind):
    """Returns a comparison with a maximum or minimum as a disjunction.

    kind is "lemax", "ltmax", "minle" or "minlt".
    """
    strict = kind in ("ltmax", "minlt")
    rel, nrel = ("<", "<_") if strict else ("<_", "<")
    flip = "ltnled" if strict else "lenltd"
    if kind in ("lemax", "ltmax"):
        t = "if ( B <_ C , C , B )"
        base = "maxle" if strict else "maxlt"
        concl = f"( A {rel} {t} <-> ( A {rel} B \\/ A {rel} C ) )"
        neg = f"( B {nrel} A /\\ C {nrel} A )"
        cl = f"( ( B e. RR /\\ C e. RR /\\ A e. RR ) -> ( {t} {nrel} A <-> " \
             f"{neg} ) )"
        steps = [
            ("m", "ifcld", "c b", f"|- ( ph -> {t} e. RR )"),
            ("s1", flip, "a m"),
            ("s2i", base, "", "|- " + cl),
            ("s2", "syl3anc", "b c a s2i"),
            ("t1", flip, "a b"),
            ("t2", flip, "a c"),
        ]
        ors = f"( -. B {nrel} A \\/ -. C {nrel} A )"
        left = f"( A {rel} B \\/ A {rel} C )"
    else:
        t = MIN
        base = "lemin" if strict else "ltmin"
        concl = f"( {t} {rel} C <-> ( A {rel} C \\/ B {rel} C ) )"
        neg = f"( C {nrel} A /\\ C {nrel} B )"
        cl = f"( ( C e. RR /\\ A e. RR /\\ B e. RR ) -> ( C {nrel} {t} <-> " \
             f"{neg} ) )"
        steps = [
            ("m", "ifcld", "a b", f"|- ( ph -> {t} e. RR )"),
            ("s1", flip, "m c"),
            ("s2i", base, "", "|- " + cl),
            ("s2", "syl3anc", "c a b s2i"),
            ("t1", flip, "a c"),
            ("t2", flip, "b c"),
        ]
        ors = f"( -. C {nrel} A \\/ -. C {nrel} B )"
        left = f"( A {rel} C \\/ B {rel} C )"
    return thm(
        label, lean, MLIN, text, ABC, f"|- ( ph -> {concl} )",
        steps + [
            ("s3", "notbid", "s2"),
            ("s4", "ianor", "", f"|- ( -. {neg} <-> {ors} )"),
            ("s5", "bitrdi", "s3 s4"),
            ("t3", "orbi12d", "t1 t2", f"|- ( ph -> ( {left} <-> {ors} ) )"),
            ("s6", "bitrd", "s1 s5"),
            ("s7", "bitr4d", "s6 t3"),
        ],
    )


lemaxord = orform(
    "lemaxord", "le__max__iff",
    "A real is at most the maximum of two reals exactly when it is at most "
    "one of them.  Compare ~ maxle .", "lemax",
)
ltmaxord = orform(
    "ltmaxord", "lt__max__iff",
    "A real is less than the maximum of two reals exactly when it is less "
    "than one of them.  Compare ~ maxlt .", "ltmax",
)
minleord = orform(
    "minleord", "min__le__iff",
    "The minimum of two reals is at most a real exactly when one of them "
    "is.  Compare ~ lemin .", "minle",
)
minltord = orform(
    "minltord", "min__lt__iff",
    "The minimum of two reals is less than a real exactly when one of them "
    "is.  Compare ~ ltmin .", "minlt",
)

HCD = [("h1", "|- ( ph -> A <_ C )"), ("h2", "|- ( ph -> B <_ D )")]
YMX = "if ( C <_ D , D , C )"
le2maxd = thm(
    "le2maxd", "max__le__max", MMIN,
    "The maximum is monotone in both arguments.  Compare ~ le2addd .",
    ABCD + HCD,
    f"|- ( ph -> {MAX} <_ {YMX} )",
    [("y", "ifcld", "d c", f"|- ( ph -> {YMX} e. RR )")]
    + bound("u1", "max1", "C", "D", "c", "d", f"C <_ {YMX}")
    + [("u2", "letrd", "a c y h1 u1")]
    + bound("v1", "max2", "C", "D", "c", "d", f"D <_ {YMX}")
    + [
        ("v2", "letrd", "b d y h2 v1"),
        ("wi", "maxle", "", f"|- ( ( A e. RR /\\ B e. RR /\\ {YMX} e. RR ) "
         f"-> ( {MAX} <_ {YMX} <-> ( A <_ {YMX} /\\ B <_ {YMX} ) ) )"),
        ("w", "syl3anc", "a b y wi"),
        ("s", "mpbir2and", "u2 v2 w"),
    ],
)

YMN = "if ( C <_ D , C , D )"
le2mind = thm(
    "le2mind", "min__le__min", MMIN,
    "The minimum is monotone in both arguments.  Compare ~ le2maxd .",
    ABCD + HCD,
    f"|- ( ph -> {MIN} <_ {YMN} )",
    [("x", "ifcld", "a b", f"|- ( ph -> {MIN} e. RR )")]
    + bound("u1", "min1", "A", "B", "a", "b", f"{MIN} <_ A")
    + [("u2", "letrd", "x a c u1 h1")]
    + bound("v1", "min2", "A", "B", "a", "b", f"{MIN} <_ B")
    + [
        ("v2", "letrd", "x b d v1 h2"),
        ("wi", "lemin", "", f"|- ( ( {MIN} e. RR /\\ C e. RR /\\ D e. RR ) "
         f"-> ( {MIN} <_ {YMN} <-> ( {MIN} <_ C /\\ {MIN} <_ D ) ) )"),
        ("w", "syl3anc", "x c d wi"),
        ("s", "mpbir2and", "u2 v2 w"),
    ],
)

EQ = "( abs ` A ) = A"
absidbd = thm(
    "absidbd", "abs__eq__self", MABS,
    "A real equals its absolute value exactly when it is nonnegative.  "
    "Compare ~ absidd .",
    [("a", h("A"))],
    f"|- ( ph -> ( {EQ} <-> 0 <_ A ) )",
    [
        ("ac", "recnd", "a"),
        ("r1", "simpr", "", f"|- ( ( ph /\\ {EQ} ) -> {EQ} )"),
        ctx(EQ, "r0", "ac", "A e. CC"),
        ("r2", "absge0d", "r0"),
        ("r3", "breqtrd", "r2 r1"),
        ("r4", "ex", "r3"),
        ctx("0 <_ A", "l1", "a", "A e. RR"),
        ("l2", "simpr", "", "|- ( ( ph /\\ 0 <_ A ) -> 0 <_ A )"),
        ("l3", "absidd", "l1 l2"),
        ("l4", "ex", "l3"),
        ("s", "impbid", "r4 l4"),
    ],
)

absle0d = thm(
    "absle0d", "abs__nonpos__iff", MGABS,
    "The absolute value of a real is at most zero exactly when the real is "
    "zero.  Compare ~ abs00ad .",
    [("a", h("A"))],
    "|- ( ph -> ( ( abs ` A ) <_ 0 <-> A = 0 ) )",
    [
        ("ac", "recnd", "a"),
        ("g", "absge0d", "ac"),
        ("ar", "abscld", "ac"),
        ("zr", "0red", "", "|- ( ph -> 0 e. RR )"),
        ("t1", "letri3d", "ar zr"),
        ("t2", "biantrud", "g", "|- ( ph -> ( ( abs ` A ) <_ 0 <-> "
         "( ( abs ` A ) <_ 0 /\\ 0 <_ ( abs ` A ) ) ) )"),
        ("t3", "bitr4d", "t2 t1"),
        ("t4", "abs00ad", "ac"),
        ("t5", "bitrd", "t3 t4"),
    ],
)

abseqabsd = thm(
    "abseqabsd", "abs__eq__abs", MGABS,
    "Two reals have the same absolute value exactly when they are equal or "
    "opposite.  Compare ~ sqabs and ~ sqeqor .",
    AB,
    "|- ( ph -> ( ( abs ` A ) = ( abs ` B ) <-> ( A = B \\/ A = -u B ) ) )",
    [
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("s1i", "sqabs", "", "|- ( ( A e. RR /\\ B e. RR ) -> "
         "( ( A ^ 2 ) = ( B ^ 2 ) <-> ( abs ` A ) = ( abs ` B ) ) )"),
        ("s1", "syl2anc", "a b s1i"),
        ("s2i", "sqeqor", "", "|- ( ( A e. CC /\\ B e. CC ) -> "
         "( ( A ^ 2 ) = ( B ^ 2 ) <-> ( A = B \\/ A = -u B ) ) )"),
        ("s2", "syl2anc", "ac bc s2i"),
        ("s3", "bitr3d", "s1 s2"),
    ],
)

ALL = [
    minnegd, maxsub1d, minsub1d, minmul1d, maxdiv1d, mindiv1d, sqabslt1d,
    sqabsge1d, sqabsgt1d, absmax2difled, absmin2difled, maxcomd, mincomd,
    lemaxord, ltmaxord, minleord, minltord, le2maxd, le2mind, absidbd,
    absle0d, abseqabsd,
]
