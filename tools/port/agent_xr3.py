"""Extended reals, third pass: products of infinities, negated factors,
distribution over subtraction, subtraction with an infinite term, sums equal
to plus infinity with a real term, and infinities as bounds of all reals."""
AUTHOR = "opus"
MOPS = "Mathlib.Data.EReal.Operations"
MBAS = "Mathlib.Data.EReal.Basic"
MRING = "Mathlib.Algebra.Ring.Defs"

XX = "( A e. RR* /\\ B e. RR* )"
XR = "( A e. RR* /\\ B e. RR )"
RX = "( A e. RR /\\ B e. RR* )"


def thm(label, lean, module, text, concl, steps, dv=None):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=concl, steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def infmul(label, lean, text, concl, base, inf, pos):
    """Returns a product of two infinities as an instance of ` base `."""
    lt = f"0 < {inf}" if pos else f"{inf} < 0"
    return thm(
        label, lean, MOPS, text, f"|- {concl}",
        [
            ("a", "pnfxr" if inf == "+oo" else "mnfxr", ""),
            ("b", "0ltpnf" if pos else "mnflt0", ""),
            ("c", base, "",
             f"|- ( ( {inf} e. RR* /\\ {lt} ) -> {concl} )"),
            ("r", "mp2an", "a b c"),
        ],
    )


xmulpnfmnf = infmul(
    "xmulpnfmnf", "EReal.top__mul__bot",
    "Plus infinity times minus infinity is minus infinity.  Compare "
    "~ xmulpnfpnf .",
    "( +oo *e -oo ) = -oo", "xmulmnf1", "+oo", True,
)

xmulmnfpnf = infmul(
    "xmulmnfpnf", "EReal.bot__mul__top",
    "Minus infinity times plus infinity is minus infinity.  Compare "
    "~ xmulpnfmnf .",
    "( -oo *e +oo ) = -oo", "xmulmnf2", "+oo", True,
)

xmulmnfmnf = infmul(
    "xmulmnfmnf", "EReal.bot__mul__bot",
    "Minus infinity times minus infinity is plus infinity.  Compare "
    "~ xmulpnfpnf .",
    "( -oo *e -oo ) = +oo", "xmulmnf1n", "-oo", False,
)

xmul2neg = thm(
    "xmul2neg", "neg__mul__neg", MRING,
    "The product of two negated extended reals.  Extended real version of "
    "~ mul2neg .",
    f"|- ( {XX} -> ( -e A *e -e B ) = ( A *e B ) )",
    [
        ("a", "simpl", "", f"|- ( {XX} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XX} -> B e. RR* )"),
        ("nb", "xnegcld", "b"),
        ("t1", "xmulneg1", "",
         "|- ( ( A e. RR* /\\ -e B e. RR* ) -> "
         "( -e A *e -e B ) = -e ( A *e -e B ) )"),
        ("t2", "syl2anc", "a nb t1"),
        ("t3", "xmulneg2", "",
         f"|- ( {XX} -> ( A *e -e B ) = -e ( A *e B ) )"),
        ("t4", "xnegeq", "",
         "|- ( ( A *e -e B ) = -e ( A *e B ) -> "
         "-e ( A *e -e B ) = -e -e ( A *e B ) )"),
        ("t5", "syl", "t3 t4"),
        ("t6", "xmulcld", "a b"),
        ("t7a", "xnegneg", "",
         "|- ( ( A *e B ) e. RR* -> -e -e ( A *e B ) = ( A *e B ) )"),
        ("t7", "syl", "t6 t7a"),
        ("r", "3eqtrd", "t2 t5 t7"),
    ],
)

P1 = "( A e. RR /\\ B e. RR* /\\ C e. RR* )"
xsubdi = thm(
    "xsubdi", "EReal.mul__sub__of__nonneg__of__ne__top", MOPS,
    "Distribution of a real factor over extended real subtraction.  Mathlib "
    "needs a nonnegative factor, but since ` ( +oo +e -oo ) = 0 ` here any "
    "real factor works.  Compare ~ xadddi .",
    f"|- ( {P1} -> ( A *e ( B +e -e C ) ) = "
    "( ( A *e B ) +e -e ( A *e C ) ) )",
    [
        ("a", "simp1", "", f"|- ( {P1} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {P1} -> B e. RR* )"),
        ("c", "simp3", "", f"|- ( {P1} -> C e. RR* )"),
        ("ax", "rexrd", "a"),
        ("nc", "xnegcld", "c"),
        ("t1", "xadddi", "",
         "|- ( ( A e. RR /\\ B e. RR* /\\ -e C e. RR* ) -> "
         "( A *e ( B +e -e C ) ) = ( ( A *e B ) +e ( A *e -e C ) ) )"),
        ("t2", "syl3anc", "a b nc t1"),
        ("t3", "xmulneg2", "",
         "|- ( ( A e. RR* /\\ C e. RR* ) -> "
         "( A *e -e C ) = -e ( A *e C ) )"),
        ("t4", "syl2anc", "ax c t3"),
        ("t5", "oveq2d", "t4",
         f"|- ( {P1} -> ( ( A *e B ) +e ( A *e -e C ) ) = "
         "( ( A *e B ) +e -e ( A *e C ) ) )"),
        ("r", "eqtrd", "t2 t5"),
    ],
)

P2 = "( A e. RR* /\\ B e. RR* /\\ C e. RR )"
xsubdir = thm(
    "xsubdir", "EReal.sub__mul__of__nonneg__of__ne__top", MOPS,
    "Distribution of a real factor over extended real subtraction.  Mathlib "
    "needs a nonnegative factor, but since ` ( +oo +e -oo ) = 0 ` here any "
    "real factor works.  Compare ~ xadddir .",
    f"|- ( {P2} -> ( ( A +e -e B ) *e C ) = "
    "( ( A *e C ) +e -e ( B *e C ) ) )",
    [
        ("a", "simp1", "", f"|- ( {P2} -> A e. RR* )"),
        ("b", "simp2", "", f"|- ( {P2} -> B e. RR* )"),
        ("c", "simp3", "", f"|- ( {P2} -> C e. RR )"),
        ("cx", "rexrd", "c"),
        ("nb", "xnegcld", "b"),
        ("t1", "xadddir", "",
         "|- ( ( A e. RR* /\\ -e B e. RR* /\\ C e. RR ) -> "
         "( ( A +e -e B ) *e C ) = ( ( A *e C ) +e ( -e B *e C ) ) )"),
        ("t2", "syl3anc", "a nb c t1"),
        ("t3", "xmulneg1", "",
         "|- ( ( B e. RR* /\\ C e. RR* ) -> "
         "( -e B *e C ) = -e ( B *e C ) )"),
        ("t4", "syl2anc", "b cx t3"),
        ("t5", "oveq2d", "t4",
         f"|- ( {P2} -> ( ( A *e C ) +e ( -e B *e C ) ) = "
         "( ( A *e C ) +e -e ( B *e C ) ) )"),
        ("r", "eqtrd", "t2 t5"),
    ],
)


def subinf(label, lean, text, inf, ne, val, neg, base):
    """Returns ` A ` minus an infinity, as a sum with the negated infinity."""
    other = "+oo" if inf == "-oo" else "-oo"
    hyp = f"( A e. RR* /\\ A =/= {ne} )"
    return thm(
        label, lean, MOPS, text,
        f"|- ( {hyp} -> ( A +e -e {inf} ) = {val} )",
        [
            ("t1", neg, ""),
            ("t2", "oveq2i", "t1",
             f"|- ( A +e -e {inf} ) = ( A +e {other} )"),
            ("t3", base, "", f"|- ( {hyp} -> ( A +e {other} ) = {val} )"),
            ("r", "eqtrid", "t2 t3"),
        ],
    )


xsubmnf = subinf(
    "xsubmnf", "EReal.sub__bot",
    "An extended real other than minus infinity minus minus infinity is "
    "plus infinity.",
    "-oo", "-oo", "+oo", "xnegmnf", "xaddpnf1",
)

xsubpnf = subinf(
    "xsubpnf", "EReal.sub__top",
    "An extended real other than plus infinity minus plus infinity is minus "
    "infinity.  Mathlib needs no hypothesis, but here "
    "` ( +oo +e -oo ) = 0 ` .",
    "+oo", "+oo", "-oo", "xnegpnf", "xaddmnf1",
)


def infsub(label, lean, text, inf, ne, eqlem, base):
    """Returns an infinity minus an extended real ` A `."""
    hyp = f"( A e. RR* /\\ A =/= {ne} )"
    other = "-oo" if inf == "+oo" else "+oo"
    return thm(
        label, lean, MOPS, text,
        f"|- ( {hyp} -> ( {inf} +e -e A ) = {inf} )",
        [
            ("a", "simpl", "", f"|- ( {hyp} -> A e. RR* )"),
            ("n", "simpr", "", f"|- ( {hyp} -> A =/= {ne} )"),
            ("t1", eqlem, "",
             f"|- ( A e. RR* -> ( -e A = {other} <-> A = {ne} ) )"),
            ("t2", "syl", "a t1"),
            ("t3", "necon3bid", "t2",
             f"|- ( {hyp} -> ( -e A =/= {other} <-> A =/= {ne} ) )"),
            ("t4", "mpbird", "n t3"),
            ("na", "xnegcld", "a"),
            ("t5", base, "",
             f"|- ( ( -e A e. RR* /\\ -e A =/= {other} ) -> "
             f"( {inf} +e -e A ) = {inf} )"),
            ("r", "syl2anc", "na t4 t5"),
        ],
    )


xpnfsub = infsub(
    "xpnfsub", "EReal.top__sub",
    "Plus infinity minus an extended real other than plus infinity is plus "
    "infinity.",
    "+oo", "+oo", "xnegeqmnf", "xaddpnf2",
)

xmnfsub = infsub(
    "xmnfsub", "EReal.bot__sub",
    "Minus infinity minus an extended real other than minus infinity is "
    "minus infinity.  Mathlib needs no hypothesis, but here "
    "` ( -oo +e +oo ) = 0 ` .",
    "-oo", "-oo", "xnegeqpnf", "xaddmnf2",
)

E1 = "( A +e B ) = +oo"
D1 = f"( {XR} /\\ {E1} )"
xaddeqpnf1 = thm(
    "xaddeqpnf1", "EReal.add__coe__eq__top__iff", MOPS,
    "An extended real plus a real is plus infinity iff the extended real "
    "is.  Compare ~ xaddeqpnf .",
    f"|- ( {XR} -> ( {E1} <-> A = +oo ) )",
    [
        ("a", "simpl", "", f"|- ( {XR} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XR} -> B e. RR )"),
        ("bx", "rexrd", "b"),
        ("bn", "renemnfd", "b"),
        ("bp", "renepnfd", "b"),
        ("p1", "xaddpnf2", "",
         "|- ( ( B e. RR* /\\ B =/= -oo ) -> ( +oo +e B ) = +oo )"),
        ("p2", "syl2anc", "bx bn p1"),
        ("q1", "oveq1", "",
         "|- ( A = +oo -> ( A +e B ) = ( +oo +e B ) )"),
        ("q2", "eqeq1d", "q1",
         f"|- ( A = +oo -> ( {E1} <-> ( +oo +e B ) = +oo ) )"),
        ("q3", "biimprcd", "q2",
         f"|- ( ( +oo +e B ) = +oo -> ( A = +oo -> {E1} ) )"),
        ("q4", "syl", "p2 q3"),
        ("r1", "xpncan", "",
         f"|- ( {XR} -> ( ( A +e B ) +e -e B ) = A )"),
        ("r2", "xnegeqmnf", "",
         "|- ( B e. RR* -> ( -e B = -oo <-> B = +oo ) )"),
        ("r3", "syl", "bx r2"),
        ("r4", "necon3bid", "r3",
         f"|- ( {XR} -> ( -e B =/= -oo <-> B =/= +oo ) )"),
        ("r5", "mpbird", "bp r4"),
        ("nb", "xnegcld", "bx"),
        ("r6", "xaddpnf2", "",
         "|- ( ( -e B e. RR* /\\ -e B =/= -oo ) -> "
         "( +oo +e -e B ) = +oo )"),
        ("r7", "syl2anc", "nb r5 r6"),
        ("s1", "adantr", "r1",
         f"|- ( {D1} -> ( ( A +e B ) +e -e B ) = A )"),
        ("s2", "simpr", "", f"|- ( {D1} -> {E1} )"),
        ("s3", "oveq1d", "s2",
         f"|- ( {D1} -> ( ( A +e B ) +e -e B ) = ( +oo +e -e B ) )"),
        ("s4", "adantr", "r7", f"|- ( {D1} -> ( +oo +e -e B ) = +oo )"),
        ("s5", "eqtrd", "s3 s4"),
        ("s6", "eqtr3d", "s1 s5"),
        ("s7", "ex", "s6"),
        ("r", "impbid", "s7 q4"),
    ],
)

xaddeqpnf2 = thm(
    "xaddeqpnf2", "EReal.coe__add__eq__top__iff", MOPS,
    "A real plus an extended real is plus infinity iff the extended real "
    "is.  Compare ~ xaddeqpnf1 .",
    f"|- ( {RX} -> ( {E1} <-> B = +oo ) )",
    [
        ("a", "simpl", "", f"|- ( {RX} -> A e. RR )"),
        ("b", "simpr", "", f"|- ( {RX} -> B e. RR* )"),
        ("ax", "rexrd", "a"),
        ("c1", "xaddcom", "",
         f"|- ( {XX} -> ( A +e B ) = ( B +e A ) )"),
        ("c2", "syl2anc", "ax b c1"),
        ("c3", "eqeq1d", "c2",
         f"|- ( {RX} -> ( {E1} <-> ( B +e A ) = +oo ) )"),
        ("c4", "xaddeqpnf1", "",
         "|- ( ( B e. RR* /\\ A e. RR ) -> "
         "( ( B +e A ) = +oo <-> B = +oo ) )"),
        ("c5", "syl2anc", "b a c4"),
        ("r", "bitrd", "c3 c5"),
    ],
)

xsubaddcan1 = thm(
    "xsubaddcan1", "EReal.sub__add__cancel__right", MOPS,
    "A real minus the sum of an extended real and that real.  Compare "
    "~ xnpcan .",
    f"|- ( {XR} -> ( B +e -e ( A +e B ) ) = -e A )",
    [
        ("a", "simpl", "", f"|- ( {XR} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XR} -> B e. RR )"),
        ("bx", "rexrd", "b"),
        ("na", "xnegcld", "a"),
        ("nb", "xnegcld", "bx"),
        ("t1", "xnegdi", "",
         f"|- ( {XX} -> -e ( A +e B ) = ( -e A +e -e B ) )"),
        ("t2", "syl2anc", "a bx t1"),
        ("t3", "oveq2d", "t2",
         f"|- ( {XR} -> ( B +e -e ( A +e B ) ) = "
         "( B +e ( -e A +e -e B ) ) )"),
        ("s", "xaddcld", "na nb"),
        ("t4", "xaddcom", "",
         "|- ( ( B e. RR* /\\ ( -e A +e -e B ) e. RR* ) -> "
         "( B +e ( -e A +e -e B ) ) = ( ( -e A +e -e B ) +e B ) )"),
        ("t5", "syl2anc", "bx s t4"),
        ("t6", "xnpcan", "",
         "|- ( ( -e A e. RR* /\\ B e. RR ) -> "
         "( ( -e A +e -e B ) +e B ) = -e A )"),
        ("t7", "syl2anc", "na b t6"),
        ("r", "3eqtrd", "t3 t5 t7"),
    ],
)

xsubaddcan2 = thm(
    "xsubaddcan2", "EReal.sub__add__cancel__left", MOPS,
    "A real minus the sum of that real and an extended real.  Compare "
    "~ xsubaddcan1 .",
    f"|- ( {XR} -> ( B +e -e ( B +e A ) ) = -e A )",
    [
        ("a", "simpl", "", f"|- ( {XR} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XR} -> B e. RR )"),
        ("bx", "rexrd", "b"),
        ("c1", "xaddcom", "",
         "|- ( ( B e. RR* /\\ A e. RR* ) -> ( B +e A ) = ( A +e B ) )"),
        ("c2", "syl2anc", "bx a c1"),
        ("c3", "xnegeq", "",
         "|- ( ( B +e A ) = ( A +e B ) -> "
         "-e ( B +e A ) = -e ( A +e B ) )"),
        ("c4", "syl", "c2 c3"),
        ("c5", "oveq2d", "c4",
         f"|- ( {XR} -> ( B +e -e ( B +e A ) ) = "
         "( B +e -e ( A +e B ) ) )"),
        ("c6", "xsubaddcan1", "",
         f"|- ( {XR} -> ( B +e -e ( A +e B ) ) = -e A )"),
        ("r", "eqtrd", "c5 c6"),
    ],
)


def eqinf(label, lean, text, top):
    """Returns: an extended real is an infinity iff it is beyond every real.

    ` top ` selects plus infinity (every real is below) or minus infinity.
    """
    inf, far = ("+oo", "-oo") if top else ("-oo", "+oo")
    rel = (lambda v: f"{v} < A") if top else (lambda v: f"A < {v}")
    al = f"A. x e. RR {rel('x')}"
    c = f"( A e. RR* /\\ {al} )"
    d = f"( {c} /\\ A e. RR )"
    bnd = "ltpnf" if top else "mnflt"
    bstmt = "x < +oo" if top else "-oo < x"
    zero = "0 < -oo" if top else "+oo < 0"
    nlt = "nltmnf" if top else "pnfnlt"
    nltst = ("|- ( 0 e. RR* -> -. 0 < -oo )" if top
             else "|- ( 0 e. RR* -> -. +oo < 0 )")
    other = "xrnemnf" if top else "xrnepnf"
    otherst = (
        "|- ( ( A e. RR* /\\ A =/= -oo ) -> ( A e. RR \\/ A = +oo ) )"
        if top else
        "|- ( ( A e. RR* /\\ A =/= +oo ) -> ( A e. RR \\/ A = -oo ) )")
    return thm(
        label, lean, MBAS, text,
        f"|- ( A e. RR* -> ( A = {inf} <-> {al} ) )",
        [
            ("f1", bnd, "", f"|- ( x e. RR -> {bstmt} )"),
            ("f2", "rgen", "f1", f"|- A. x e. RR {bstmt}"),
            ("f3", "breq2" if top else "breq1", "",
             f"|- ( A = {inf} -> ( {rel('x')} <-> {bstmt} ) )"),
            ("f4", "ralbidv", "f3",
             f"|- ( A = {inf} -> ( {al} <-> A. x e. RR {bstmt} ) )"),
            ("f5", "mpbiri", "f2 f4"),
            ("f6", "a1i", "f5",
             f"|- ( A e. RR* -> ( A = {inf} -> {al} ) )"),
            ("g1", "simpl", "", f"|- ( {c} -> A e. RR* )"),
            ("g2", "simpr", "", f"|- ( {c} -> {al} )"),
            ("g3", "breq1" if top else "breq2", "",
             f"|- ( x = 0 -> ( {rel('x')} <-> {rel('0')} ) )"),
            ("g4", "0re", ""),
            ("g5", "a1i", "g4", f"|- ( {c} -> 0 e. RR )"),
            ("g6", "rspcdva", "g3 g2 g5"),
            ("h1", "0xr", ""),
            ("h2", nlt, "", nltst),
            ("h3", "ax-mp", "h1 h2"),
            ("h4", "breq2" if top else "breq1", "",
             f"|- ( A = {far} -> ( {rel('0')} <-> {zero} ) )"),
            ("h5", "mtbiri", "h3 h4"),
            ("h6", "necon2ai", "h5", f"|- ( {rel('0')} -> A =/= {far} )"),
            ("g7", "syl", "g6 h6"),
            ("g8a", other, "", otherst.replace(") -> (", ") <-> (")),
            ("g8", "biimpi", "g8a", otherst),
            ("g9", "syl2anc", "g1 g7 g8"),
            ("g10", "ord", "g9"),
            ("k1", "simpr", "", f"|- ( {d} -> A e. RR )"),
            ("k2", "breq1" if top else "breq2", "",
             "|- ( x = A -> ( " + rel("x") + " <-> A < A ) )"),
            ("k3", "adantr", "g2", f"|- ( {d} -> {al} )"),
            ("k4", "rspcdva", "k2 k3 k1"),
            ("k5", "ltnrd", "k1"),
            ("k6", "pm2.65da", "k4 k5"),
            ("g11", "mpd", "k6 g10"),
            ("g12", "ex", "g11"),
            ("r", "impbid", "f6 g12"),
        ],
        dv=["$d x A $."],
    )


xreqpnf = eqinf(
    "xreqpnf", "EReal.eq__top__iff__forall__lt",
    "An extended real is plus infinity iff every real is less than it.  "
    "Compare ~ xrpnf .",
    True,
)

xreqmnf = eqinf(
    "xreqmnf", "EReal.eq__bot__iff__forall__lt",
    "An extended real is minus infinity iff it is less than every real.  "
    "Compare ~ xreqpnf .",
    False,
)

ALL = [
    xmulpnfmnf, xmulmnfpnf, xmulmnfmnf, xmul2neg, xsubdi, xsubdir,
    xsubmnf, xsubpnf, xpnfsub, xmnfsub, xaddeqpnf1, xaddeqpnf2,
    xsubaddcan1, xsubaddcan2, xreqpnf, xreqmnf,
]
