"""Nonnegative extended reals ` ( 0 [,] +oo ) ` with ` +e ` and ` *e `
(Mathlib ENNReal), and the dense order of the extended reals."""
AUTHOR = "opus"
MOPS = "Mathlib.Basic.ENNReal.Operations"
MUNIT = "Mathlib.Algebra.Group.Units.Basic"
MZERO = "Mathlib.Algebra.GroupWithZero.Defs"
MMON = "Mathlib.Algebra.Order.Monoid.Unbundled.Basic"
MEX = "Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE"
MGRP = "Mathlib.Algebra.Order.Group.Unbundled.Basic"
MORD = "Mathlib.Order.Basic"

NM = "( ( A e. RR* /\\ A =/= -oo ) /\\ ( B e. RR* /\\ B =/= -oo ) )"
G2 = "( A e. ( 0 [,] +oo ) /\\ B e. ( 0 [,] +oo ) )"


def thm(label, lean, module, text, concl, steps, hyps=None, dv=None):
    """Packs one theorem."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=hyps or [],
        concl=concl, steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


def lift(name, src, ctx, stmt):
    """Returns an ` adantr ` step moving ` src ` into the context ` ctx `."""
    return (name, "adantr", src, f"|- ( {ctx} -> {stmt} )")


def pinf(name, ref, var, other, ctx):
    """Steps proving ` ( ctx /\\ var = +oo ) -> ( A +e B ) = +oo `."""
    c = f"( {ctx} /\\ {var} = +oo )"
    sub = "( +oo +e B )" if var == "A" else "( A +e +oo )"
    pick = "simpr" if var == "A" else "simpl"
    return [
        (name + "1", "simpr", "", f"|- ( {c} -> {var} = +oo )"),
        (name + "2", "oveq1d" if var == "A" else "oveq2d", name + "1",
         f"|- ( {c} -> ( A +e B ) = {sub} )"),
        (name + "3", ref, "",
         f"|- ( ( {other} e. RR* /\\ {other} =/= -oo ) -> {sub} = +oo )"),
        (name + "4", pick, "",
         f"|- ( {ctx} -> ( {other} e. RR* /\\ {other} =/= -oo ) )"),
        (name + "5", "syl", f"{name}4 {name}3"),
        lift(name + "6", name + "5", c, f"{sub} = +oo"),
        (name + "7", "eqtrd", f"{name}2 {name}6"),
        (name + "8", "ex", name + "7"),
    ]


NN = "( A =/= +oo /\\ B =/= +oo )"
Q1 = f"( {NM} /\\ {NN} )"
xaddeqpnf = thm(
    "xaddeqpnf", "ENNReal.add__eq__top", MOPS,
    "The sum of two extended reals that are not minus infinity is plus "
    "infinity iff one of them is.  Mathlib states it for nonnegative "
    "extended reals.  Compare ~ xaddnepnf and ~ xaddpnf1b .",
    f"|- ( {NM} -> ( ( A +e B ) = +oo <-> ( A = +oo \\/ B = +oo ) ) )",
    [
        ("a", "simpll", "", f"|- ( {NM} -> A e. RR* )"),
        ("b", "simprl", "", f"|- ( {NM} -> B e. RR* )"),
        lift("qa", "a", Q1, "A e. RR*"),
        lift("qb", "b", Q1, "B e. RR*"),
        ("qan", "simprl", "", f"|- ( {Q1} -> A =/= +oo )"),
        ("qbn", "simprr", "", f"|- ( {Q1} -> B =/= +oo )"),
        ("qA", "jca", "qa qan"),
        ("qB", "jca", "qb qbn"),
        ("n1", "xaddnepnf", "",
         "|- ( ( ( A e. RR* /\\ A =/= +oo ) /\\ ( B e. RR* /\\ "
         "B =/= +oo ) ) -> ( A +e B ) =/= +oo )"),
        ("n2", "syl2anc", "qA qB n1"),
        ("n3", "ex", "n2"),
        ("n4", "neanior", "",
         f"|- ( {NN} <-> -. ( A = +oo \\/ B = +oo ) )"),
        ("n4a", "a1i", "n4",
         f"|- ( {NM} -> ( {NN} <-> -. ( A = +oo \\/ B = +oo ) ) )"),
        ("n5", "sylbird", "n4a n3"),
        ("n6", "necon4bd", "n5"),
    ] + pinf("p", "xaddpnf2", "A", "B", NM)
      + pinf("q", "xaddpnf1", "B", "A", NM) + [
        ("j", "jaod", "p8 q8"),
        ("r", "impbid", "n6 j"),
    ],
)


def lt_from_eq(name, v, ctx, mem):
    """Steps turning ` v = +oo ` into ` v < +oo ` in the form
    ` ( ctx -> ( v < +oo <-> -. v = +oo ) ) `."""
    return [
        (name + "0", "nltpnft", "",
         f"|- ( {v} e. RR* -> ( {v} = +oo <-> -. {v} < +oo ) )"),
        (name + "1", "syl", f"{mem} {name}0"),
        (name + "2", "con2bid", name + "1"),
    ]


xaddltpnf = thm(
    "xaddltpnf", "ENNReal.add__lt__top", MOPS,
    "The sum of two extended reals that are not minus infinity is less "
    "than plus infinity iff both are.  Mathlib states it for nonnegative "
    "extended reals.  Compare ~ xaddeqpnf .",
    f"|- ( {NM} -> ( ( A +e B ) < +oo <-> ( A < +oo /\\ B < +oo ) ) )",
    [
        ("a", "simpll", "", f"|- ( {NM} -> A e. RR* )"),
        ("b", "simprl", "", f"|- ( {NM} -> B e. RR* )"),
        ("s", "xaddcld", "a b"),
        ("e1", "xaddeqpnf", "",
         f"|- ( {NM} -> ( ( A +e B ) = +oo <-> "
         "( A = +oo \\/ B = +oo ) ) )"),
        ("e2", "notbid", "e1"),
    ] + lt_from_eq("k", "( A +e B )", NM, "s") + [
        ("k3", "bitrd", "k2 e2"),
        ("io", "ioran", "",
         "|- ( -. ( A = +oo \\/ B = +oo ) <-> "
         "( -. A = +oo /\\ -. B = +oo ) )"),
        ("k4", "bitrdi", "k3 io"),
    ] + lt_from_eq("ka", "A", NM, "a") + lt_from_eq("kb", "B", NM, "b") + [
        ("m", "anbi12d", "ka2 kb2"),
        ("r", "bitr4d", "k4 m"),
    ],
)


def mem2():
    """Membership steps ` a ` , ` a0 ` , ` b ` , ` b0 ` and ` z ` under
    ` G2 ` ."""
    out = [("z0", "0xr", ""), ("z", "a1i", "z0", f"|- ( {G2} -> 0 e. RR* )")]
    for v, pick in (("A", "simpl"), ("B", "simpr")):
        w = v.lower()
        out += [
            ("g" + w, pick, "", f"|- ( {G2} -> {v} e. ( 0 [,] +oo ) )"),
            ("e" + w, "elxrge0", "",
             f"|- ( {v} e. ( 0 [,] +oo ) <-> ( {v} e. RR* /\\ 0 <_ {v} ) )"),
            ("m" + w, "sylib", f"g{w} e{w}"),
            (w, "simpld", "m" + w),
            (w + "0", "simprd", "m" + w),
        ]
    return out


AD = "( A +e B ) = 0"
C1 = f"( {G2} /\\ {AD} )"
D1 = f"( {G2} /\\ ( A = 0 /\\ B = 0 ) )"
xrge0addeq0 = thm(
    "xrge0addeq0", "add__eq__zero", MUNIT,
    "A sum of two nonnegative extended reals is zero iff both terms are "
    "zero.  Mathlib states it for monoids without nontrivial additive "
    "units, such as the nonnegative extended reals.  Compare "
    "~ xnn0xadd0 .",
    f"|- ( {G2} -> ( {AD} <-> ( A = 0 /\\ B = 0 ) ) )",
    mem2() + [
        lift("ca", "a", C1, "A e. RR*"),
        lift("cb", "b", C1, "B e. RR*"),
        lift("ca0", "a0", C1, "0 <_ A"),
        lift("cb0", "b0", C1, "0 <_ B"),
        lift("cz", "z", C1, "0 e. RR*"),
        ("l1", "xleadd2a", "",
         "|- ( ( ( 0 e. RR* /\\ B e. RR* /\\ A e. RR* ) /\\ 0 <_ B ) -> "
         "( A +e 0 ) <_ ( A +e B ) )"),
        ("l2", "syl31anc", "cz cb ca cb0 l1"),
        ("l3", "xaddrid", "", "|- ( A e. RR* -> ( A +e 0 ) = A )"),
        ("l4", "syl", "ca l3"),
        ("l5", "simpr", "", f"|- ( {C1} -> {AD} )"),
        ("l6", "3brtr3d", "l2 l4 l5"),
        ("l7", "xrletrid", "ca cz l6 ca0"),
        ("m1", "xleadd1a", "",
         "|- ( ( ( 0 e. RR* /\\ A e. RR* /\\ B e. RR* ) /\\ 0 <_ A ) -> "
         "( 0 +e B ) <_ ( A +e B ) )"),
        ("m2", "syl31anc", "cz ca cb ca0 m1"),
        ("m3", "xaddlid", "", "|- ( B e. RR* -> ( 0 +e B ) = B )"),
        ("m4", "syl", "cb m3"),
        ("m6", "3brtr3d", "m2 m4 l5"),
        ("m7", "xrletrid", "cb cz m6 cb0"),
        ("l8", "jca", "l7 m7"),
        ("l9", "ex", "l8"),
        ("d1", "simprl", "", f"|- ( {D1} -> A = 0 )"),
        ("d2", "simprr", "", f"|- ( {D1} -> B = 0 )"),
        ("d3", "oveq12d", "d1 d2",
         f"|- ( {D1} -> ( A +e B ) = ( 0 +e 0 ) )"),
        ("d4", "xaddrid", "", "|- ( 0 e. RR* -> ( 0 +e 0 ) = 0 )"),
        ("d5", "ax-mp", "z0 d4"),
        ("d6", "a1i", "d5", f"|- ( {D1} -> ( 0 +e 0 ) = 0 )"),
        ("d7", "eqtrd", "d3 d6"),
        ("d8", "ex", "d7"),
        ("r", "impbid", "l9 d8"),
    ],
)


def nzfac(v):
    """Steps ` f{v}8 ` : ` ( G2 -> ( ( A *e B ) =/= 0 -> v =/= 0 ) ) ` and
    ` p{v} ` : ` ( G2 -> ( v =/= 0 -> 0 < v ) ) ` ."""
    w = v.lower()
    o = "B" if v == "A" else "A"
    e = f"( {G2} /\\ {v} = 0 )"
    sub = "( 0 *e B )" if v == "A" else "( A *e 0 )"
    return [
        (f"f{w}1", "simpr", "", f"|- ( {e} -> {v} = 0 )"),
        (f"f{w}2", "oveq1d" if v == "A" else "oveq2d", f"f{w}1",
         f"|- ( {e} -> ( A *e B ) = {sub} )"),
        (f"f{w}3", "xmul02" if v == "A" else "xmul01", "",
         f"|- ( {o} e. RR* -> {sub} = 0 )"),
        (f"f{w}4", "syl", f"{o.lower()} f{w}3"),
        lift(f"f{w}5", f"f{w}4", e, f"{sub} = 0"),
        (f"f{w}6", "eqtrd", f"f{w}2 f{w}5"),
        (f"f{w}7", "ex", f"f{w}6"),
        (f"f{w}8", "necon3d", f"f{w}7"),
        (f"p{w}1", "xrleltne", "",
         f"|- ( ( 0 e. RR* /\\ {v} e. RR* /\\ 0 <_ {v} ) -> "
         f"( 0 < {v} <-> {v} =/= 0 ) )"),
        (f"p{w}2", "syl3anc", f"z {w} {w}0 p{w}1"),
        (f"p{w}", "biimprd", f"p{w}2"),
        (f"h{w}", "syld", f"f{w}8 p{w}"),
    ]


PP = "( 0 < A /\\ 0 < B )"
C2 = f"( {G2} /\\ {PP} )"
C3 = f"( {G2} /\\ 0 < ( A *e B ) )"
xrge0mulgt0b = thm(
    "xrge0mulgt0b", "ENNReal.mul__pos__iff", MOPS,
    "A product of two nonnegative extended reals is positive iff both "
    "factors are.  Compare ~ xmulgt0 .",
    f"|- ( {G2} -> ( 0 < ( A *e B ) <-> {PP} ) )",
    mem2() + nzfac("A") + nzfac("B") + [
        lift("ka", "a", C3, "A e. RR*"),
        lift("kb", "b", C3, "B e. RR*"),
        lift("kz", "z", C3, "0 e. RR*"),
        ("k1", "xmulcld", "ka kb"),
        ("k2", "simpr", "", f"|- ( {C3} -> 0 < ( A *e B ) )"),
        ("k3", "xrgtned", "kz k1 k2"),
        lift("k4", "ha", C3, "( ( A *e B ) =/= 0 -> 0 < A )"),
        lift("k5", "hb", C3, "( ( A *e B ) =/= 0 -> 0 < B )"),
        ("k6", "mpd", "k3 k4"),
        ("k7", "mpd", "k3 k5"),
        ("k8", "jca", "k6 k7"),
        ("k9", "ex", "k8"),
        lift("ca", "a", C2, "A e. RR*"),
        lift("cb", "b", C2, "B e. RR*"),
        ("c1", "simprl", "", f"|- ( {C2} -> 0 < A )"),
        ("c2", "simprr", "", f"|- ( {C2} -> 0 < B )"),
        ("c3", "jca", "ca c1"),
        ("c4", "jca", "cb c2"),
        ("c5", "xmulgt0", "",
         "|- ( ( ( A e. RR* /\\ 0 < A ) /\\ ( B e. RR* /\\ 0 < B ) ) -> "
         "0 < ( A *e B ) )"),
        ("c6", "syl2anc", "c3 c4 c5"),
        ("c7", "ex", "c6"),
        ("r", "impbid", "k9 c7"),
    ],
)

TOP = "( ( A =/= 0 /\\ B = +oo ) \\/ ( A = +oo /\\ B =/= 0 ) )"
U1 = f"( {G2} /\\ ( A =/= 0 /\\ B = +oo ) )"
V1 = f"( {G2} /\\ ( A = +oo /\\ B =/= 0 ) )"
Q2 = f"( {G2} /\\ ( A =/= +oo /\\ B =/= +oo ) )"
K2 = f"( {G2} /\\ ( A *e B ) = +oo )"


def real(v):
    """Steps ` t{v}4 ` : ` ( G2 -> ( v =/= +oo -> v e. RR ) ) ` ."""
    w = v.lower()
    return [
        (f"t{w}1", "xrge0nre", "",
         f"|- ( ( {v} e. ( 0 [,] +oo ) /\\ -. {v} e. RR ) -> {v} = +oo )"),
        (f"t{w}2", "ex", f"t{w}1"),
        (f"t{w}3", "necon1ad", f"t{w}2"),
        (f"t{w}4", "syl", f"g{w} t{w}3"),
    ]


xrge0muleqpnf = thm(
    "xrge0muleqpnf", "ENNReal.mul__eq__top", MOPS,
    "A product of two nonnegative extended reals is plus infinity iff one "
    "factor is plus infinity and the other is nonzero.  Compare "
    "~ xmulpnf1 and ~ xaddeqpnf .",
    f"|- ( {G2} -> ( ( A *e B ) = +oo <-> {TOP} ) )",
    mem2() + nzfac("A") + nzfac("B") + real("A") + real("B") + [
        ("qa1", "simprl", "", f"|- ( {Q2} -> A =/= +oo )"),
        lift("qa2", "ta4", Q2, "( A =/= +oo -> A e. RR )"),
        ("qa3", "mpd", "qa1 qa2"),
        ("qb1", "simprr", "", f"|- ( {Q2} -> B =/= +oo )"),
        lift("qb2", "tb4", Q2, "( B =/= +oo -> B e. RR )"),
        ("qb3", "mpd", "qb1 qb2"),
        ("q4", "rexmul", "",
         "|- ( ( A e. RR /\\ B e. RR ) -> ( A *e B ) = ( A x. B ) )"),
        ("q5", "syl2anc", "qa3 qb3 q4"),
        ("q6", "remulcld", "qa3 qb3"),
        ("q7", "eqeltrd", "q5 q6"),
        ("q8", "renepnfd", "q7"),
        ("q9", "ex", "q8"),
        ("q10", "neanior", "",
         "|- ( ( A =/= +oo /\\ B =/= +oo ) <-> "
         "-. ( A = +oo \\/ B = +oo ) )"),
        ("q11", "a1i", "q10",
         f"|- ( {G2} -> ( ( A =/= +oo /\\ B =/= +oo ) <-> "
         "-. ( A = +oo \\/ B = +oo ) ) )"),
        ("q12", "sylbird", "q11 q9"),
        ("q13", "necon4bd", "q12"),
        ("k1", "simpr", "", f"|- ( {K2} -> ( A *e B ) = +oo )"),
        lift("kz", "z", K2, "0 e. RR*"),
        ("kp0", "pnfxr", ""),
        ("kp", "a1i", "kp0", f"|- ( {K2} -> +oo e. RR* )"),
        ("kl0", "0ltpnf", ""),
        ("kl", "a1i", "kl0", f"|- ( {K2} -> 0 < +oo )"),
        ("k2", "xrgtned", "kz kp kl"),
        ("k3", "eqnetrd", "k1 k2"),
        lift("k4", "fa8", K2, "( ( A *e B ) =/= 0 -> A =/= 0 )"),
        lift("k5", "fb8", K2, "( ( A *e B ) =/= 0 -> B =/= 0 )"),
        ("k6", "mpd", "k3 k4"),
        ("k7", "mpd", "k3 k5"),
        lift("k8", "q13", K2,
             "( ( A *e B ) = +oo -> ( A = +oo \\/ B = +oo ) )"),
        ("k9", "mpd", "k1 k8"),
        ("k10", "simpr", "", f"|- ( ( {K2} /\\ A = +oo ) -> A = +oo )"),
        lift("k11", "k7", f"( {K2} /\\ A = +oo )", "B =/= 0"),
        ("k12", "jca", "k10 k11"),
        ("k13", "olcd", "k12", f"|- ( ( {K2} /\\ A = +oo ) -> {TOP} )"),
        ("k14", "simpr", "", f"|- ( ( {K2} /\\ B = +oo ) -> B = +oo )"),
        lift("k15", "k6", f"( {K2} /\\ B = +oo )", "A =/= 0"),
        ("k16", "jca", "k15 k14"),
        ("k17", "orcd", "k16", f"|- ( ( {K2} /\\ B = +oo ) -> {TOP} )"),
        ("k18", "mpjaodan", "k13 k17 k9"),
        ("k19", "ex", "k18"),
        ("u1", "simprl", "", f"|- ( {U1} -> A =/= 0 )"),
        ("u2", "simprr", "", f"|- ( {U1} -> B = +oo )"),
        lift("u3", "pa", U1, "( A =/= 0 -> 0 < A )"),
        ("u4", "mpd", "u1 u3"),
        lift("u5", "a", U1, "A e. RR*"),
        ("u6", "xmulpnf1", "",
         "|- ( ( A e. RR* /\\ 0 < A ) -> ( A *e +oo ) = +oo )"),
        ("u7", "syl2anc", "u5 u4 u6"),
        ("u8", "oveq2d", "u2", f"|- ( {U1} -> ( A *e B ) = ( A *e +oo ) )"),
        ("u9", "eqtrd", "u8 u7"),
        ("u10", "ex", "u9"),
        ("v1", "simprr", "", f"|- ( {V1} -> B =/= 0 )"),
        ("v2", "simprl", "", f"|- ( {V1} -> A = +oo )"),
        lift("v3", "pb", V1, "( B =/= 0 -> 0 < B )"),
        ("v4", "mpd", "v1 v3"),
        lift("v5", "b", V1, "B e. RR*"),
        ("v6", "xmulpnf2", "",
         "|- ( ( B e. RR* /\\ 0 < B ) -> ( +oo *e B ) = +oo )"),
        ("v7", "syl2anc", "v5 v4 v6"),
        ("v8", "oveq1d", "v2", f"|- ( {V1} -> ( A *e B ) = ( +oo *e B ) )"),
        ("v9", "eqtrd", "v8 v7"),
        ("v10", "ex", "v9"),
        ("w", "jaod", "u10 v10"),
        ("r", "impbid", "k19 w"),
    ],
)


def posnz(p, c, x, y, xr, yr, xpos, ynz):
    """Steps ending in ` {p}z ` : ` ( c -> ( x *e y ) =/= 0 ) ` from
    ` xr ` : ` x e. RR* ` , ` yr ` : ` y e. RR* ` , ` xpos ` : ` 0 < x ` and
    ` ynz ` : ` y =/= 0 ` , all in the context ` c ` ."""
    xy = f"( {x} *e {y} )"
    cp = f"( {c} /\\ 0 < {y} )"
    cn = f"( {c} /\\ {y} < 0 )"
    xg = f"( ( {x} e. RR* /\\ 0 < {x} ) /\\ "
    return [
        (p + "z0", "0xr", ""),
        (p + "zc", "a1i", p + "z0", f"|- ( {c} -> 0 e. RR* )"),
        (p + "t0", "xrlttri2", "",
         f"|- ( ( {y} e. RR* /\\ 0 e. RR* ) -> ( {y} =/= 0 <-> "
         f"( {y} < 0 \\/ 0 < {y} ) ) )"),
        (p + "t1", "syl2anc", f"{yr} {p}zc {p}t0"),
        (p + "o", "mpbid", f"{ynz} {p}t1"),
        (p + "c1", "xmulgt0", "",
         f"|- ( {xg}( {y} e. RR* /\\ 0 < {y} ) ) -> 0 < {xy} )"),
        lift(p + "c2", xr, cp, f"{x} e. RR*"),
        lift(p + "c3", yr, cp, f"{y} e. RR*"),
        lift(p + "c4", xpos, cp, f"0 < {x}"),
        lift(p + "c5", p + "zc", cp, "0 e. RR*"),
        (p + "c6", "simpr", "", f"|- ( {cp} -> 0 < {y} )"),
        (p + "c7", "jca", f"{p}c2 {p}c4"),
        (p + "c8", "jca", f"{p}c3 {p}c6"),
        (p + "c9", "syl2anc", f"{p}c7 {p}c8 {p}c1"),
        (p + "c10", "xmulcld", f"{p}c2 {p}c3"),
        (p + "c11", "xrgtned", f"{p}c5 {p}c10 {p}c9"),
        lift(p + "n2", xr, cn, f"{x} e. RR*"),
        lift(p + "n3", yr, cn, f"{y} e. RR*"),
        lift(p + "n4", xpos, cn, f"0 < {x}"),
        lift(p + "n5", p + "zc", cn, "0 e. RR*"),
        (p + "n6", "simpr", "", f"|- ( {cn} -> {y} < 0 )"),
        (p + "n7", "xlt0neg1", "",
         f"|- ( {y} e. RR* -> ( {y} < 0 <-> 0 < -e {y} ) )"),
        (p + "n8", "syl", f"{p}n3 {p}n7"),
        (p + "n9", "mpbid", f"{p}n6 {p}n8"),
        (p + "n10", "xnegcld", f"{p}n3"),
        (p + "n11", "jca", f"{p}n2 {p}n4"),
        (p + "n12", "jca", f"{p}n10 {p}n9"),
        (p + "n13", "xmulgt0", "",
         f"|- ( {xg}( -e {y} e. RR* /\\ 0 < -e {y} ) ) -> "
         f"0 < ( {x} *e -e {y} ) )"),
        (p + "n14", "syl2anc", f"{p}n11 {p}n12 {p}n13"),
        (p + "n15", "xmulneg2", "",
         f"|- ( ( {x} e. RR* /\\ {y} e. RR* ) -> "
         f"( {x} *e -e {y} ) = -e {xy} )"),
        (p + "n16", "syl2anc", f"{p}n2 {p}n3 {p}n15"),
        (p + "n17", "breqtrd", f"{p}n14 {p}n16"),
        (p + "n18", "xmulcld", f"{p}n2 {p}n3"),
        (p + "n19", "xnegcld", f"{p}n18"),
        (p + "n20", "xrgtned", f"{p}n5 {p}n19 {p}n17"),
        (p + "n21", "xnegeq0", "",
         f"|- ( {xy} e. RR* -> ( -e {xy} = 0 <-> {xy} = 0 ) )"),
        (p + "n22", "syl", f"{p}n18 {p}n21"),
        (p + "n23", "necon3bid", f"{p}n22"),
        (p + "n24", "mpbid", f"{p}n20 {p}n23"),
        (p + "z", "mpjaodan", f"{p}n24 {p}c11 {p}o"),
    ]


XX = "( A e. RR* /\\ B e. RR* )"
NZ = "( A =/= 0 /\\ B =/= 0 )"
Q3 = f"( {XX} /\\ {NZ} )"
QP = f"( {Q3} /\\ 0 < A )"
QN = f"( {Q3} /\\ A < 0 )"
xmul0or = thm(
    "xmul0or", "mul__eq__zero", MZERO,
    "A product of extended reals is zero iff one of the factors is zero.  "
    "Mathlib states it for monoids with zero without zero divisors, which "
    "include the extended reals and the nonnegative extended reals.  "
    "Compare ~ mul0or .",
    f"|- ( {XX} -> ( ( A *e B ) = 0 <-> ( A = 0 \\/ B = 0 ) ) )",
    [
        ("a", "simpl", "", f"|- ( {XX} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XX} -> B e. RR* )"),
        lift("qa", "a", Q3, "A e. RR*"),
        lift("qb", "b", Q3, "B e. RR*"),
        ("qan", "simprl", "", f"|- ( {Q3} -> A =/= 0 )"),
        ("qbn", "simprr", "", f"|- ( {Q3} -> B =/= 0 )"),
        ("z0", "0xr", ""),
        ("qz", "a1i", "z0", f"|- ( {Q3} -> 0 e. RR* )"),
        ("t0", "xrlttri2", "",
         "|- ( ( A e. RR* /\\ 0 e. RR* ) -> ( A =/= 0 <-> "
         "( A < 0 \\/ 0 < A ) ) )"),
        ("t1", "syl2anc", "qa qz t0"),
        ("o", "mpbid", "qan t1"),
        lift("pa", "qa", QP, "A e. RR*"),
        lift("pb", "qb", QP, "B e. RR*"),
        lift("pbn", "qbn", QP, "B =/= 0"),
        ("pap", "simpr", "", f"|- ( {QP} -> 0 < A )"),
    ] + posnz("p", QP, "A", "B", "pa", "pb", "pap", "pbn") + [
        lift("na", "qa", QN, "A e. RR*"),
        lift("nb", "qb", QN, "B e. RR*"),
        lift("nbn", "qbn", QN, "B =/= 0"),
        ("nl", "simpr", "", f"|- ( {QN} -> A < 0 )"),
        ("nl1", "xlt0neg1", "",
         "|- ( A e. RR* -> ( A < 0 <-> 0 < -e A ) )"),
        ("nl2", "syl", "na nl1"),
        ("nap", "mpbid", "nl nl2"),
        ("nax", "xnegcld", "na"),
    ] + posnz("n", QN, "-e A", "B", "nax", "nb", "nap", "nbn") + [
        ("m1", "xmulneg1", "",
         "|- ( ( A e. RR* /\\ B e. RR* ) -> "
         "( -e A *e B ) = -e ( A *e B ) )"),
        ("m2", "syl2anc", "na nb m1"),
        ("m3", "eqnetrrd", "m2 nz"),
        ("m4", "xmulcld", "na nb"),
        ("m5", "xnegeq0", "",
         "|- ( ( A *e B ) e. RR* -> ( -e ( A *e B ) = 0 <-> "
         "( A *e B ) = 0 ) )"),
        ("m6", "syl", "m4 m5"),
        ("m7", "necon3bid", "m6"),
        ("m8", "mpbid", "m3 m7"),
        ("m9", "mpjaodan", "m8 pz o"),
        ("m10", "ex", "m9"),
        ("m11", "neanior", "",
         f"|- ( {NZ} <-> -. ( A = 0 \\/ B = 0 ) )"),
        ("m12", "a1i", "m11",
         f"|- ( {XX} -> ( {NZ} <-> -. ( A = 0 \\/ B = 0 ) ) )"),
        ("m13", "sylbird", "m12 m10"),
        ("m14", "necon4bd", "m13"),
        ("e1", "simpr", "", f"|- ( ( {XX} /\\ A = 0 ) -> A = 0 )"),
        ("e2", "oveq1d", "e1",
         f"|- ( ( {XX} /\\ A = 0 ) -> ( A *e B ) = ( 0 *e B ) )"),
        ("e3", "xmul02", "", "|- ( B e. RR* -> ( 0 *e B ) = 0 )"),
        ("e4", "syl", "b e3"),
        lift("e5", "e4", f"( {XX} /\\ A = 0 )", "( 0 *e B ) = 0"),
        ("e6", "eqtrd", "e2 e5"),
        ("e7", "ex", "e6"),
        ("f1", "simpr", "", f"|- ( ( {XX} /\\ B = 0 ) -> B = 0 )"),
        ("f2", "oveq2d", "f1",
         f"|- ( ( {XX} /\\ B = 0 ) -> ( A *e B ) = ( A *e 0 ) )"),
        ("f3", "xmul01", "", "|- ( A e. RR* -> ( A *e 0 ) = 0 )"),
        ("f4", "syl", "a f3"),
        lift("f5", "f4", f"( {XX} /\\ B = 0 )", "( A *e 0 ) = 0"),
        ("f6", "eqtrd", "f2 f5"),
        ("f7", "ex", "f6"),
        ("j", "jaod", "e7 f7"),
        ("r", "impbid", "m14 j"),
    ],
)


def multop(label, lean, left):
    """Returns ` ( A *e +oo ) ` or ` ( +oo *e A ) ` as an ` if ` ."""
    h = "A e. ( 0 [,] +oo )"
    prod = "( +oo *e A )" if left else "( A *e +oo )"
    zprod = "( +oo *e 0 )" if left else "( 0 *e +oo )"
    t = f"( {h} /\\ A = 0 )"
    f = f"( {h} /\\ -. A = 0 )"
    side = "left" if left else "right"
    other = "xrge0mulpnf" if left else "xrge0pnfmul"
    return thm(
        label, lean, MOPS,
        f"Multiplication of a nonnegative extended real by plus infinity "
        f"on the {side}.  Compare ~ {'xmulpnf2' if left else 'xmulpnf1'} "
        f"and ~ {other} .",
        f"|- ( {h} -> {prod} = if ( A = 0 , 0 , +oo ) )",
        [
            ("e", "elxrge0", "",
             f"|- ( {h} <-> ( A e. RR* /\\ 0 <_ A ) )"),
            ("e1", "biimpi", "e"),
            ("a", "simpld", "e1"),
            ("a0", "simprd", "e1"),
            ("z0", "0xr", ""),
            ("z", "a1i", "z0", f"|- ( {h} -> 0 e. RR* )"),
            ("t1", "simpr", "", f"|- ( {t} -> A = 0 )"),
            ("t2", "oveq2d" if left else "oveq1d", "t1",
             f"|- ( {t} -> {prod} = {zprod} )"),
            ("t3", "pnfxr", ""),
            ("t4", "xmul01" if left else "xmul02", "",
             f"|- ( +oo e. RR* -> {zprod} = 0 )"),
            ("t5", "ax-mp", "t3 t4"),
            ("t6", "a1i", "t5", f"|- ( {t} -> {zprod} = 0 )"),
            ("t7", "eqtrd", "t2 t6"),
            ("t8", "eqcomd", "t7"),
            ("f1", "simpr", "", f"|- ( {f} -> -. A = 0 )"),
            ("f2", "neqned", "f1"),
            ("p1", "xrleltne", "",
             "|- ( ( 0 e. RR* /\\ A e. RR* /\\ 0 <_ A ) -> "
             "( 0 < A <-> A =/= 0 ) )"),
            ("p2", "syl3anc", "z a a0 p1"),
            lift("p3", "p2", f, "( 0 < A <-> A =/= 0 )"),
            ("p4", "mpbird", "f2 p3"),
            lift("p5", "a", f, "A e. RR*"),
            ("p6", "xmulpnf2" if left else "xmulpnf1", "",
             f"|- ( ( A e. RR* /\\ 0 < A ) -> {prod} = +oo )"),
            ("p7", "syl2anc", "p5 p4 p6"),
            ("p8", "eqcomd", "p7"),
            ("r1", "ifeqda", "t8 p8"),
            ("r", "eqcomd", "r1"),
        ],
    )


xrge0mulpnf = multop("xrge0mulpnf", "ENNReal.mul__top'", False)
xrge0pnfmul = multop("xrge0pnfmul", "ENNReal.top__mul'", True)

def can(label, lean, left):
    """Cancellation of a real term in ` +e ` ."""
    if left:
        hyp = "( A e. RR /\\ B e. RR* /\\ C e. RR* )"
        x, y, k = "( A +e B )", "( A +e C )", "A"
        eq, res = f"{x} = {y}", "B = C"
        u, v = "B", "C"
        ref, pat = "xpncan2", lambda w: f"( ( A +e {w} ) +e -e A )"
        rel = "addcan"
        oth = "xaddcan2"
        mem = [("k", "simp1", "", f"|- ( {hyp} -> A e. RR )"),
               ("u", "simp2", "", f"|- ( {hyp} -> B e. RR* )"),
               ("v", "simp3", "", f"|- ( {hyp} -> C e. RR* )")]
        rev = ("ov", "oveq2", "", f"|- ( B = C -> {x} = {y} )")
    else:
        hyp = "( A e. RR* /\\ B e. RR* /\\ C e. RR )"
        x, y, k = "( A +e C )", "( B +e C )", "C"
        eq, res = f"{x} = {y}", "A = B"
        u, v = "A", "B"
        ref, pat = "xpncan", lambda w: f"( ( {w} +e C ) +e -e C )"
        rel = "addcan2"
        oth = "xaddcan"
        mem = [("k", "simp3", "", f"|- ( {hyp} -> C e. RR )"),
               ("u", "simp1", "", f"|- ( {hyp} -> A e. RR* )"),
               ("v", "simp2", "", f"|- ( {hyp} -> B e. RR* )")]
        rev = ("ov", "oveq1", "", f"|- ( A = B -> {x} = {y} )")
    c = f"( {hyp} /\\ {eq} )"
    return thm(
        label, lean, MOPS,
        "Cancellation of a real term in a sum of extended reals.  Mathlib "
        "states it for nonnegative extended reals with a finite term.  "
        f"Compare ~ {rel} and ~ {oth} .",
        f"|- ( {hyp} -> ( {eq} <-> {res} ) )",
        mem + [
            ("e1", "simpr", "", f"|- ( {c} -> {eq} )"),
            ("e2", "oveq1d", "e1",
             f"|- ( {c} -> ( {x} +e -e {k} ) = ( {y} +e -e {k} ) )"),
            ("p0", ref, "",
             f"|- ( ( {u} e. RR* /\\ {k} e. RR ) -> {pat(u)} = {u} )"),
            ("p1", "syl2anc", "u k p0"),
            lift("p2", "p1", c, f"{pat(u)} = {u}"),
            ("q0", ref, "",
             f"|- ( ( {v} e. RR* /\\ {k} e. RR ) -> {pat(v)} = {v} )"),
            ("q1", "syl2anc", "v k q0"),
            lift("q2", "q1", c, f"{pat(v)} = {v}"),
            ("e3", "eqtr3d", "p2 e2"),
            ("e4", "eqtrd", "e3 q2"),
            ("e5", "ex", "e4"),
            rev,
            ("ov1", "a1i", "ov", f"|- ( {hyp} -> ( {res} -> {eq} ) )"),
            ("r", "impbid", "e5 ov1"),
        ],
    )


xaddcan = can("xaddcan", "ENNReal.add__right__inj", True)
xaddcan2 = can("xaddcan2", "ENNReal.add__left__inj", False)

XR = "( A e. RR* /\\ B e. RR )"
xltaddpos = thm(
    "xltaddpos", "ENNReal.lt__add__right", MOPS,
    "Adding a positive extended real to a real makes it larger, and "
    "conversely.  Mathlib states one direction for nonnegative extended "
    "reals.  Compare ~ ltaddpos .",
    f"|- ( {XR} -> ( 0 < A <-> B < ( B +e A ) ) )",
    [
        ("a", "simpl", "", f"|- ( {XR} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XR} -> B e. RR )"),
        ("z0", "0xr", ""),
        ("z", "a1i", "z0", f"|- ( {XR} -> 0 e. RR* )"),
        ("t0", "xltadd2", "",
         "|- ( ( 0 e. RR* /\\ A e. RR* /\\ B e. RR ) -> "
         "( 0 < A <-> ( B +e 0 ) < ( B +e A ) ) )"),
        ("t1", "syl3anc", "z a b t0"),
        ("bx", "rexrd", "b"),
        ("t2", "xaddrid", "", "|- ( B e. RR* -> ( B +e 0 ) = B )"),
        ("t3", "syl", "bx t2"),
        ("t4", "breq1d", "t3",
         f"|- ( {XR} -> ( ( B +e 0 ) < ( B +e A ) <-> "
         "B < ( B +e A ) ) )"),
        ("r", "bitrd", "t1 t4"),
    ],
)


def lifts(ctx, items):
    """Returns ` adantr ` steps for ` (name, src, stmt) ` items."""
    return [lift(n, s, ctx, t) for n, s, t in items]


P4 = ("( ( ( A e. RR* /\\ 0 <_ A ) /\\ B e. RR* ) /\\ "
      "( ( C e. RR* /\\ 0 <_ C ) /\\ D e. RR* ) )")
C4 = f"( {P4} /\\ ( A <_ B /\\ C <_ D ) )"
xlemul12a = thm(
    "xlemul12a", "mul__le__mul'", MMON,
    "Comparison of products of extended reals with nonnegative factors.  "
    "Mathlib states it for ordered monoids such as the nonnegative "
    "extended reals.  Compare ~ lemul12a and ~ xle2add .",
    f"|- ( {P4} -> ( ( A <_ B /\\ C <_ D ) -> "
    "( A *e C ) <_ ( B *e D ) ) )",
    [
        ("pa", "simpll", "", f"|- ( {P4} -> ( A e. RR* /\\ 0 <_ A ) )"),
        ("pa1", "simpld", "pa"),
        ("pa2", "simprd", "pa"),
        ("pb", "simplr", "", f"|- ( {P4} -> B e. RR* )"),
        ("pc", "simprl", "", f"|- ( {P4} -> ( C e. RR* /\\ 0 <_ C ) )"),
        ("pc1", "simpld", "pc"),
        ("pd", "simprr", "", f"|- ( {P4} -> D e. RR* )"),
    ] + lifts(C4, [
        ("ca", "pa1", "A e. RR*"), ("ca0", "pa2", "0 <_ A"),
        ("cb", "pb", "B e. RR*"), ("cc", "pc", "( C e. RR* /\\ 0 <_ C )"),
        ("cc1", "pc1", "C e. RR*"), ("cd", "pd", "D e. RR*"),
    ]) + [
        ("h1", "simprl", "", f"|- ( {C4} -> A <_ B )"),
        ("h2", "simprr", "", f"|- ( {C4} -> C <_ D )"),
        ("z0", "0xr", ""),
        ("z", "a1i", "z0", f"|- ( {C4} -> 0 e. RR* )"),
        ("l0", "xlemul1a", "",
         "|- ( ( ( A e. RR* /\\ B e. RR* /\\ ( C e. RR* /\\ 0 <_ C ) ) /\\ "
         "A <_ B ) -> ( A *e C ) <_ ( B *e C ) )"),
        ("l1", "syl31anc", "ca cb cc h1 l0"),
        ("b0", "xrletrd", "z ca cb ca0 h1"),
        ("bb", "jca", "cb b0"),
        ("l2", "xlemul2a", "",
         "|- ( ( ( C e. RR* /\\ D e. RR* /\\ ( B e. RR* /\\ 0 <_ B ) ) /\\ "
         "C <_ D ) -> ( B *e C ) <_ ( B *e D ) )"),
        ("l3", "syl31anc", "cc1 cd bb h2 l2"),
        ("m1", "xmulcld", "ca cc1"),
        ("m2", "xmulcld", "cb cc1"),
        ("m3", "xmulcld", "cb cd"),
        ("l4", "xrletrd", "m1 m2 m3 l1 l3"),
        ("r", "ex", "l4"),
    ],
)

P5 = ("( ( ( A e. RR* /\\ B e. RR* ) /\\ ( 0 <_ A /\\ A < B ) ) /\\ "
      "( ( C e. RR* /\\ D e. RR* ) /\\ ( 0 <_ C /\\ C < D ) ) )")
E5 = f"( {P5} /\\ 0 = A )"
G5 = f"( {P5} /\\ 0 < A )"
xltmul12a = thm(
    "xltmul12a", "ENNReal.mul__lt__mul", MOPS,
    "Comparison of products of extended reals with nonnegative factors "
    "and strict inequalities.  Mathlib states it for nonnegative extended "
    "reals.  Compare ~ ltmul12a and ~ xlemul12a .",
    f"|- ( {P5} -> ( A *e C ) < ( B *e D ) )",
    [
        ("x0", "simpll", "", f"|- ( {P5} -> ( A e. RR* /\\ B e. RR* ) )"),
        ("a", "simpld", "x0"),
        ("b", "simprd", "x0"),
        ("x1", "simplr", "", f"|- ( {P5} -> ( 0 <_ A /\\ A < B ) )"),
        ("a0", "simpld", "x1"),
        ("ab", "simprd", "x1"),
        ("y0", "simprl", "", f"|- ( {P5} -> ( C e. RR* /\\ D e. RR* ) )"),
        ("c", "simpld", "y0"),
        ("d", "simprd", "y0"),
        ("y1", "simprr", "", f"|- ( {P5} -> ( 0 <_ C /\\ C < D ) )"),
        ("c0", "simpld", "y1"),
        ("cd", "simprd", "y1"),
        ("z0", "0xr", ""),
        ("z", "a1i", "z0", f"|- ( {P5} -> 0 e. RR* )"),
        ("bp", "xrlelttrd", "z a b a0 ab"),
        ("dp", "xrlelttrd", "z c d c0 cd"),
        ("d0", "xrltled", "z d dp"),
        ("dd", "jca", "d d0"),
        ("abl", "xrltled", "a b ab"),
        ("o0", "xrleloe", "",
         "|- ( ( 0 e. RR* /\\ A e. RR* ) -> ( 0 <_ A <-> "
         "( 0 < A \\/ 0 = A ) ) )"),
        ("o1", "syl2anc", "z a o0"),
        ("o", "mpbid", "a0 o1"),
        ("bb", "jca", "b bp"),
        ("ddp", "jca", "d dp"),
        ("q0", "xmulgt0", "",
         "|- ( ( ( B e. RR* /\\ 0 < B ) /\\ ( D e. RR* /\\ 0 < D ) ) -> "
         "0 < ( B *e D ) )"),
        ("q1", "syl2anc", "bb ddp q0"),
        ("q2", "xmul02", "", "|- ( C e. RR* -> ( 0 *e C ) = 0 )"),
        ("q3", "syl", "c q2"),
    ] + lifts(E5, [
        ("ec", "q3", "( 0 *e C ) = 0"),
        ("eq", "q1", "0 < ( B *e D )"),
    ]) + [
        ("e1", "simpr", "", f"|- ( {E5} -> 0 = A )"),
        ("e2", "oveq1d", "e1", f"|- ( {E5} -> ( 0 *e C ) = ( A *e C ) )"),
        ("e3", "eqtr3d", "e2 ec"),
        ("e4", "eqbrtrd", "e3 eq"),
    ] + lifts(G5, [
        ("ga", "a", "A e. RR*"), ("gb", "b", "B e. RR*"),
        ("gc", "c", "C e. RR*"), ("gd", "d", "D e. RR*"),
        ("gz", "z", "0 e. RR*"), ("gab", "ab", "A < B"),
        ("gcd", "cd", "C < D"), ("gdd", "dd", "( D e. RR* /\\ 0 <_ D )"),
        ("gabl", "abl", "A <_ B"),
    ]) + [
        ("g1", "simpr", "", f"|- ( {G5} -> 0 < A )"),
        ("g2", "jca", "g1 gab"),
        ("g3", "xrre2", "",
         "|- ( ( ( 0 e. RR* /\\ A e. RR* /\\ B e. RR* ) /\\ "
         "( 0 < A /\\ A < B ) ) -> A e. RR )"),
        ("g4", "syl31anc", "gz ga gb g2 g3"),
        ("g5", "elrpd", "g4 g1"),
        ("g6", "xltmul2", "",
         "|- ( ( C e. RR* /\\ D e. RR* /\\ A e. RR+ ) -> "
         "( C < D <-> ( A *e C ) < ( A *e D ) ) )"),
        ("g7", "syl3anc", "gc gd g5 g6"),
        ("g8", "mpbid", "gcd g7"),
        ("g9", "xlemul1a", "",
         "|- ( ( ( A e. RR* /\\ B e. RR* /\\ ( D e. RR* /\\ 0 <_ D ) ) /\\ "
         "A <_ B ) -> ( A *e D ) <_ ( B *e D ) )"),
        ("g10", "syl31anc", "ga gb gdd gabl g9"),
        ("g11", "xmulcld", "ga gc"),
        ("g12", "xmulcld", "ga gd"),
        ("g13", "xmulcld", "gb gd"),
        ("g14", "xrltletrd", "g11 g12 g13 g8 g10"),
        ("r", "mpjaodan", "g14 e4 o"),
    ],
)

ABCP = [
    ("a", "|- ( ph -> A e. RR* )"), ("b", "|- ( ph -> B e. RR* )"),
    ("c", "|- ( ph -> C e. RR* )"), ("p", "|- ( ph -> 0 <_ C )"),
]


def mx(label, lean, kind, left):
    """Returns the product of a maximum or minimum by a nonnegative
    extended real."""
    def pr(v):
        return f"( C *e {v} )" if left else f"( {v} *e C )"
    m = "if ( A <_ B , B , A )" if kind == "max" else "if ( A <_ B , A , B )"
    ac, bc = pr("A"), pr("B")
    tv, fv = (bc, ac) if kind == "max" else (ac, bc)
    t = f"if ( {ac} <_ {bc} , {tv} , {fv} )"
    le, nle = "( ph /\\ A <_ B )", "( ph /\\ -. A <_ B )"
    mono = "xlemul2a" if left else "xlemul1a"
    cp = "( C e. RR* /\\ 0 <_ C )"

    def mon(x, y):
        return (f"|- ( ( ( {x} e. RR* /\\ {y} e. RR* /\\ {cp} ) /\\ "
                f"{x} <_ {y} ) -> {pr(x)} <_ {pr(y)} )")
    if kind == "max":
        eqref = "xrmaxeq"
        eqf = (f"|- ( ( {ac} e. RR* /\\ {bc} e. RR* /\\ {bc} <_ {ac} ) -> "
               f"{t} = {ac} )")
    else:
        eqref = "xrmineq"
        eqf = (f"|- ( ( {ac} e. RR* /\\ {bc} e. RR* /\\ {bc} <_ {ac} ) -> "
               f"{t} = {bc} )")
    side = "left" if left else "right"
    word = "maximum" if kind == "max" else "minimum"
    sib = {"max": "xminmul", "min": "xmaxmul"}[kind] + ("2d" if left else "1d")
    real = {"max": "maxmul1d", "min": "minmul1d"}[kind]
    return thm(
        label, lean, MMON,
        f"Multiplying the {word} of two extended reals on the {side} by a "
        f"nonnegative extended real gives the {word} of the products.  "
        f"Mathlib states it for ordered monoids such as the nonnegative "
        f"extended reals.  Compare ~ {real} and ~ {sib} .",
        f"|- ( ph -> {pr(m)} = {t} )",
        [
            ("s1", "ovif2" if left else "ovif", "",
             f"|- {pr(m)} = if ( A <_ B , {pr(m.split()[6])} , "
             f"{pr(m.split()[8])} )"),
            ("s2", "a1i", "s1",
             f"|- ( ph -> {pr(m)} = if ( A <_ B , {pr(m.split()[6])} , "
             f"{pr(m.split()[8])} ) )"),
            ("cc", "jca", "c p"),
        ] + lifts(le, [
            ("ta", "a", "A e. RR*"), ("tb", "b", "B e. RR*"),
            ("tc", "cc", cp),
        ]) + [
            ("t1", "simpr", "", f"|- ( {le} -> A <_ B )"),
            ("t2", mono, "", mon("A", "B")),
            ("t3", "syl31anc", "ta tb tc t1 t2"),
            ("t4", "iftrued", "t3", f"|- ( {le} -> {t} = {tv} )"),
            ("t5", "eqcomd", "t4"),
        ] + lifts(nle, [
            ("fa", "a", "A e. RR*"), ("fb", "b", "B e. RR*"),
            ("fc", "cc", cp), ("fc1", "c", "C e. RR*"),
        ]) + [
            ("f1", "simpr", "", f"|- ( {nle} -> -. A <_ B )"),
            ("f2", "xrltnled", "fb fa"),
            ("f3", "mpbird", "f1 f2"),
            ("f4", "xrltled", "fb fa f3"),
            ("f5", mono, "", mon("B", "A")),
            ("f6", "syl31anc", "fb fa fc f4 f5"),
            ("f7", "xmulcld", "fc1 fa" if left else "fa fc1"),
            ("f8", "xmulcld", "fc1 fb" if left else "fb fc1"),
            ("f9", eqref, "", eqf),
            ("f10", "syl3anc", "f7 f8 f6 f9"),
            ("f11", "eqcomd", "f10"),
            ("s3", "ifeqda", "t5 f11"),
            ("r", "eqtrd", "s2 s3"),
        ],
        hyps=ABCP,
    )


xmaxmul1d = mx("xmaxmul1d", "max__mul", "max", False)
xminmul1d = mx("xminmul1d", "min__mul", "min", False)
xmaxmul2d = mx("xmaxmul2d", "mul__max", "max", True)
xminmul2d = mx("xminmul2d", "mul__min", "min", True)

DVX = ["$d x A $.", "$d x B $."]
CL = f"( {XX} /\\ A <_ B )"


def dense(label, lean, above):
    """Returns ` A <_ B ` as ` A <_ x ` for all reals ` x ` above ` B ` ,
    or as ` x <_ B ` for all reals ` x ` below ` A ` ."""
    if above:
        body = "( B < x -> A <_ x )"
        text = ("An extended real is at most another iff it is at most "
                "every real above the other.")
        oth = "xrlealllt"
    else:
        body = "( x < A -> x <_ B )"
        text = ("An extended real is at most another iff every real below "
                "it is at most the other.")
        oth = "xrleallgt"
    al = f"A. x e. RR {body}"
    hyp = body.split(" -> ")[0][2:]
    cx = f"( ( {CL} /\\ x e. RR ) /\\ {hyp} )"
    ex = f"( {XX} /\\ x e. RR )"
    bt = "( B < x /\\ x < A )"
    if above:
        first = [
            ("c5", "xrlelttrd", "c1 c2 c4 c3 c6"),
            ("c7", "xrltled", "c1 c4 c5"),
        ]
        later = [
            ("d1", "xrlenltd", "ea ex1"),
            ("d2", "imbi2d", "d1",
             f"|- ( {ex} -> ( {body} <-> ( B < x -> -. x < A ) ) )"),
            ("d3", "imnan", "",
             f"|- ( ( B < x -> -. x < A ) <-> -. {bt} )"),
            ("d4", "bitrdi", "d2 d3"),
        ]
    else:
        first = [
            ("c5", "xrltletrd", "c4 c1 c2 c6 c3"),
            ("c7", "xrltled", "c4 c2 c5"),
        ]
        later = [
            ("d1", "xrlenltd", "ex1 eb"),
            ("d2", "imbi2d", "d1",
             f"|- ( {ex} -> ( {body} <-> ( x < A -> -. B < x ) ) )"),
            ("d3", "imnan", "",
             "|- ( ( x < A -> -. B < x ) <-> -. ( x < A /\\ B < x ) )"),
            ("d3a", "bitrdi", "d2 d3"),
            ("d3b", "ancom", "",
             f"|- ( {bt} <-> ( x < A /\\ B < x ) )"),
            ("d3c", "notbii", "d3b"),
            ("d4", "bitr4di", "d3a d3c"),
        ]
    return thm(
        label, lean, MORD,
        text + "  Compare ~ xralrple and ~ " + oth + " .",
        f"|- ( {XX} -> ( A <_ B <-> {al} ) )",
        [
            ("a", "simpl", "", f"|- ( {XX} -> A e. RR* )"),
            ("b", "simpr", "", f"|- ( {XX} -> B e. RR* )"),
            lift("ca", "a", CL, "A e. RR*"),
            lift("cb", "b", CL, "B e. RR*"),
            ("cl", "simpr", "", f"|- ( {CL} -> A <_ B )"),
        ] + lifts(f"( {CL} /\\ x e. RR )", [
            ("ca1", "ca", "A e. RR*"), ("cb1", "cb", "B e. RR*"),
            ("cl1", "cl", "A <_ B"),
        ]) + lifts(cx, [
            ("c1", "ca1", "A e. RR*"), ("c2", "cb1", "B e. RR*"),
            ("c3", "cl1", "A <_ B"),
        ]) + [
            ("cx0", "simplr", "", f"|- ( {cx} -> x e. RR )"),
            ("c4", "rexrd", "cx0"),
            ("c6", "simpr", "", f"|- ( {cx} -> {hyp} )"),
        ] + first + [
            ("c8", "ex", "c7"),
            ("c9", "ralrimiva", "c8"),
            ("c10", "ex", "c9"),
            lift("ea", "a", ex, "A e. RR*"),
            lift("eb", "b", ex, "B e. RR*"),
            ("ex0", "simpr", "", f"|- ( {ex} -> x e. RR )"),
            ("ex1", "rexrd", "ex0"),
        ] + later + [
            ("d5", "biimpd", "d4"),
            ("d6", "ralimdva", "d5"),
            ("d7", "ralnex", "",
             f"|- ( A. x e. RR -. {bt} <-> -. E. x e. RR {bt} )"),
            ("d8", "imbitrdi", "d6 d7"),
            ("d9", "xrltrebtwn", "",
             f"|- ( ( B e. RR* /\\ A e. RR* ) -> ( B < A <-> "
             f"E. x e. RR {bt} ) )"),
            ("d10", "syl2anc", "b a d9"),
            ("d11", "notbid", "d10"),
            ("d12", "xrlenltd", "a b"),
            ("d13", "bitrd", "d12 d11"),
            ("d14", "sylibrd", "d8 d13"),
            ("r", "impbid", "c10 d14"),
        ],
        dv=DVX,
    )


xrleallgt = dense(
    "xrleallgt", "forall__gt__imp__ge__iff__le__of__dense", True)
xrlealllt = dense(
    "xrlealllt", "forall__lt__imp__le__iff__le__of__dense", False)

LT = "A. x e. RR+ A < ( B + x )"
LE = "A. x e. RR+ A <_ ( B + x )"
CR = f"( {XR} /\\ A <_ B )"
CRX = f"( {CR} /\\ x e. RR+ )"
PX = f"( {XR} /\\ x e. RR+ )"
xralrplt = thm(
    "xralrplt", "le__iff__forall__pos__lt__add", MGRP,
    "An extended real is at most a real iff it is less than the real plus "
    "any positive real.  Compare ~ xralrple .",
    f"|- ( {XR} -> ( A <_ B <-> {LT} ) )",
    [
        ("a", "simpl", "", f"|- ( {XR} -> A e. RR* )"),
        ("b", "simpr", "", f"|- ( {XR} -> B e. RR )"),
        lift("ca", "a", CR, "A e. RR*"),
        lift("cb", "b", CR, "B e. RR"),
        ("cl", "simpr", "", f"|- ( {CR} -> A <_ B )"),
    ] + lifts(CRX, [
        ("c1", "ca", "A e. RR*"), ("c2", "cb", "B e. RR"),
        ("c3", "cl", "A <_ B"),
    ]) + [
        ("c4", "simpr", "", f"|- ( {CRX} -> x e. RR+ )"),
        ("c5", "ltaddrp", "",
         "|- ( ( B e. RR /\\ x e. RR+ ) -> B < ( B + x ) )"),
        ("c6", "syl2anc", "c2 c4 c5"),
        ("c7", "rpred", "c4"),
        ("c8", "readdcld", "c2 c7"),
        ("c9", "rexrd", "c8"),
        ("c10", "rexrd", "c2"),
        ("c11", "xrlelttrd", "c1 c10 c9 c3 c6"),
        ("c12", "ralrimiva", "c11"),
        ("c13", "ex", "c12"),
        lift("pa", "a", PX, "A e. RR*"),
        lift("pb", "b", PX, "B e. RR"),
        ("px", "simpr", "", f"|- ( {PX} -> x e. RR+ )"),
        ("px1", "rpred", "px"),
        ("pbx", "readdcld", "pb px1"),
        ("pbx1", "rexrd", "pbx"),
        ("p1", "xrltle", "",
         "|- ( ( A e. RR* /\\ ( B + x ) e. RR* ) -> "
         "( A < ( B + x ) -> A <_ ( B + x ) ) )"),
        ("p2", "syl2anc", "pa pbx1 p1"),
        ("p3", "ralimdva", "p2"),
        ("p4", "xralrple", "", f"|- ( {XR} -> ( A <_ B <-> {LE} ) )"),
        ("p5", "sylibrd", "p3 p4"),
        ("r", "impbid", "c13 p5"),
    ],
    dv=DVX,
)

RR2 = "( A e. RR /\\ B e. RR )"
CL2 = f"( {RR2} /\\ A < B )"
EX = "E. x e. RR+ ( A + x ) = B"
PX2 = f"( {RR2} /\\ x e. RR+ )"
ltaddrpeq = thm(
    "ltaddrpeq", "lt__iff__exists__pos__add", MEX,
    "A real is less than another iff the other is the first plus a "
    "positive real.  Compare ~ difrp and ~ ltaddrp .",
    f"|- ( {RR2} -> ( A < B <-> {EX} ) )",
    [
        ("a", "simpl", "", f"|- ( {RR2} -> A e. RR )"),
        ("b", "simpr", "", f"|- ( {RR2} -> B e. RR )"),
        ("d0", "difrp", "",
         f"|- ( {RR2} -> ( A < B <-> ( B - A ) e. RR+ ) )"),
        lift("ca", "a", CL2, "A e. RR"),
        lift("cb", "b", CL2, "B e. RR"),
        lift("cd", "d0", CL2, "( A < B <-> ( B - A ) e. RR+ )"),
        ("c1", "simpr", "", f"|- ( {CL2} -> A < B )"),
        ("c2", "mpbid", "c1 cd"),
        ("e1", "simpr", "",
         f"|- ( ( {CL2} /\\ x = ( B - A ) ) -> x = ( B - A ) )"),
        ("e2", "oveq2d", "e1",
         f"|- ( ( {CL2} /\\ x = ( B - A ) ) -> "
         "( A + x ) = ( A + ( B - A ) ) )"),
        ("e3", "eqeq1d", "e2",
         f"|- ( ( {CL2} /\\ x = ( B - A ) ) -> "
         "( ( A + x ) = B <-> ( A + ( B - A ) ) = B ) )"),
        ("ac", "recnd", "ca"),
        ("bc", "recnd", "cb"),
        ("c3", "pncan3d", "ac bc"),
        ("c4", "rspcedvd", "c2 e3 c3"),
        ("c5", "ex", "c4"),
        lift("pa", "a", PX2, "A e. RR"),
        ("px", "simpr", "", f"|- ( {PX2} -> x e. RR+ )"),
        ("p1", "ltaddrp", "",
         "|- ( ( A e. RR /\\ x e. RR+ ) -> A < ( A + x ) )"),
        ("p2", "syl2anc", "pa px p1"),
        lift("p3", "p2", f"( {PX2} /\\ ( A + x ) = B )", "A < ( A + x )"),
        ("p4", "simpr", "",
         f"|- ( ( {PX2} /\\ ( A + x ) = B ) -> ( A + x ) = B )"),
        ("p5", "breqtrd", "p3 p4"),
        ("p6", "ex", "p5"),
        ("p7", "rexlimdva", "p6"),
        ("r", "impbid", "c5 p7"),
    ],
    dv=DVX,
)

H3 = "( A e. RR /\\ B e. RR /\\ A < B )"
HF = "( ( B - A ) / 2 )"
ltaddrplt = thm(
    "ltaddrplt", "exists__add__lt__and__pos__of__lt",
    "Mathlib.Algebra.Order.Field.Basic",
    "If a real is less than another, a positive real can be added to the "
    "first and keep it less than the other.  Compare ~ ltaddrpeq .",
    f"|- ( {H3} -> E. x e. RR+ ( A + x ) < B )",
    [
        ("a", "simp1", "", f"|- ( {H3} -> A e. RR )"),
        ("b", "simp2", "", f"|- ( {H3} -> B e. RR )"),
        ("l", "simp3", "", f"|- ( {H3} -> A < B )"),
        ("d0", "difrp", "",
         "|- ( ( A e. RR /\\ B e. RR ) -> ( A < B <-> "
         "( B - A ) e. RR+ ) )"),
        ("d1", "syl2anc", "a b d0"),
        ("d", "mpbid", "l d1"),
        ("h0", "rphalfcl", "", f"|- ( ( B - A ) e. RR+ -> {HF} e. RR+ )"),
        ("h", "syl", "d h0"),
        ("hl0", "rphalflt", "", f"|- ( ( B - A ) e. RR+ -> {HF} < ( B - A ) )"),
        ("hl", "syl", "d hl0"),
        ("hr", "rpred", "h"),
        ("dr", "rpred", "d"),
        ("t1", "ltadd2d", "hr dr a",
         f"|- ( {H3} -> ( {HF} < ( B - A ) <-> "
         f"( A + {HF} ) < ( A + ( B - A ) ) ) )"),
        ("t2", "mpbid", "hl t1"),
        ("ac", "recnd", "a"),
        ("bc", "recnd", "b"),
        ("t3", "pncan3d", "ac bc"),
        ("t4", "breqtrd", "t2 t3"),
        ("e1", "simpr", "", f"|- ( ( {H3} /\\ x = {HF} ) -> x = {HF} )"),
        ("e2", "oveq2d", "e1",
         f"|- ( ( {H3} /\\ x = {HF} ) -> ( A + x ) = ( A + {HF} ) )"),
        ("e3", "breq1d", "e2",
         f"|- ( ( {H3} /\\ x = {HF} ) -> ( ( A + x ) < B <-> "
         f"( A + {HF} ) < B ) )"),
        ("r", "rspcedvd", "h e3 t4"),
    ],
    dv=DVX,
)

ALL = [
    xaddeqpnf, xaddltpnf, xrge0addeq0, xrge0mulgt0b, xrge0muleqpnf, xmul0or,
    xrge0mulpnf, xrge0pnfmul, xaddcan, xaddcan2, xltaddpos,
    xlemul12a, xltmul12a, xmaxmul1d, xminmul1d, xmaxmul2d, xminmul2d,
    xrleallgt, xrlealllt, xralrplt, ltaddrpeq, ltaddrplt,
]
