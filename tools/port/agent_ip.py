"""Negation and extensionality rules for inner products in pre-Hilbert
spaces, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Analysis.InnerProductSpace.Basic"
HYPS = {
    "v": "|- V = ( Base ` W )",
    "h": "|- ., = ( .i ` W )",
    "f": "|- F = ( Scalar ` W )",
    "m": "|- M = ( invg ` W )",
    "n": "|- N = ( invg ` F )",
    "z": "|- Z = ( 0g ` F )",
    "o": "|- .0. = ( 0g ` W )",
}


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(h, HYPS[h]) for h in names.split()]


P = "( W e. PreHil /\\ A e. V /\\ B e. V )"
MW = "( -g ` W )"
MF = "( -g ` F )"
KF = "( Base ` F )"


def common(p):
    """Returns the steps that unpack the antecedent and the groups."""
    return [
        ("w", "simp1", "", f"|- ( {p} -> W e. PreHil )"),
        ("a", "simp2", "", f"|- ( {p} -> A e. V )"),
        ("b", "simp3", "", f"|- ( {p} -> B e. V )"),
        ("eqm", "eqid", "", f"|- {MW} = {MW}"),
        ("eqs", "eqid", "", f"|- {MF} = {MF}"),
        ("eqk", "eqid", "", f"|- {KF} = {KF}"),
        ("lmi", "phllmod", "", "|- ( W e. PreHil -> W e. LMod )"),
        ("lm", "syl", "w lmi"),
        ("gwi", "lmodgrp", "", "|- ( W e. LMod -> W e. Grp )"),
        ("gw", "syl", "lm gwi"),
        ("sri", "phlsrng", "f", "|- ( W e. PreHil -> F e. *Ring )"),
        ("rgi", "srngring", "", "|- ( F e. *Ring -> F e. Ring )"),
        ("ggi", "ringgrp", "", "|- ( F e. Ring -> F e. Grp )"),
        ("gfi", "3syl", "sri rgi ggi"),
        ("gf", "syl", "w gfi"),
        ("z0i", "lmod0vcl", "v o", "|- ( W e. LMod -> .0. e. V )"),
        ("z0", "syl", "lm z0i"),
        ("ab", "ipcl", "f h v eqk",
         f"|- ( {P} -> ( A ., B ) e. {KF} )"),
    ]


def neg(label, lean, text, right):
    """Packs the rule for a negated argument on one side."""
    ma, mb = ("A", "( M ` B )") if right else ("( M ` A )", "B")
    neg_of = "B" if right else "A"
    if right:
        sub = f"( A ., ( .0. {MW} B ) )"
        exp = f"( ( A ., .0. ) {MF} ( A ., B ) )"
        zr = ("ze", "ip0r", "f h v z o", f"|- ( ( W e. PreHil /\\ A e. V ) "
              f"-> ( A ., .0. ) = Z )")
        zargs = "w a ze"
        dist = ("di", "ipsubdi", "f h v eqm eqs",
                f"|- ( ( W e. PreHil /\\ ( A e. V /\\ .0. e. V /\\ B e. V ) )"
                f" -> {sub} = {exp} )")
        tri = ("tri", "3jca", "a z0 b",
               f"|- ( {P} -> ( A e. V /\\ .0. e. V /\\ B e. V ) )")
        cong = ("c1", "oveq2d", "e1", f"|- ( {P} -> ( A ., ( M ` B ) ) = "
                f"{sub} )")
        cz = ("c2", "oveq1d", "zz",
              f"|- ( {P} -> {exp} = ( Z {MF} ( A ., B ) ) )")
    else:
        sub = f"( ( .0. {MW} A ) ., B )"
        exp = f"( ( .0. ., B ) {MF} ( A ., B ) )"
        zr = ("ze", "ip0l", "f h v z o", f"|- ( ( W e. PreHil /\\ B e. V ) "
              f"-> ( .0. ., B ) = Z )")
        zargs = "w b ze"
        dist = ("di", "ipsubdir", "f h v eqm eqs",
                f"|- ( ( W e. PreHil /\\ ( .0. e. V /\\ A e. V /\\ B e. V ) )"
                f" -> {sub} = {exp} )")
        tri = ("tri", "3jca", "z0 a b",
               f"|- ( {P} -> ( .0. e. V /\\ A e. V /\\ B e. V ) )")
        cong = ("c1", "oveq1d", "e1", f"|- ( {P} -> ( ( M ` A ) ., B ) = "
                f"{sub} )")
        cz = ("c2", "oveq1d", "zz",
              f"|- ( {P} -> {exp} = ( Z {MF} ( A ., B ) ) )")
    return dict(
        label=label, lean=lean, module=BASIC, text=text,
        hyps=hyps("v h f m n z o"),
        concl=f"|- ( {P} -> ( {ma} ., {mb} ) = ( N ` ( A ., B ) ) )",
        steps=common(P) + [
            ("x", "simp3" if right else "simp2", "",
             f"|- ( {P} -> {neg_of} e. V )"),
            ("e1i", "grpinvval2", "v eqm m o",
             f"|- ( ( W e. Grp /\\ {neg_of} e. V ) -> ( M ` {neg_of} ) = "
             f"( .0. {MW} {neg_of} ) )"),
            ("e1", "syl2anc", "gw x e1i"),
            cong,
            tri,
            dist,
            ("e2", "syl2anc", "w tri di"),
            zr,
            ("zz", "syl2anc", zargs),
            cz,
            ("e3i", "grpinvval2", "eqk eqs n z",
             f"|- ( ( F e. Grp /\\ ( A ., B ) e. {KF} ) -> "
             f"( N ` ( A ., B ) ) = ( Z {MF} ( A ., B ) ) )"),
            ("e3", "syl2anc", "gf ab e3i"),
            ("t1", "3eqtrd", "c1 e2 c2",
             f"|- ( {P} -> ( {ma} ., {mb} ) = ( Z {MF} ( A ., B ) ) )"),
            ("qed", "eqtr4d", "t1 e3"),
        ],
    )


ipneg1 = neg(
    "ipneg1", "inner__neg__left",
    "The inner product with a negated left argument is the negative of the "
    "inner product.  Compare ~ ipsubdir .",
    False,
)

ipneg2 = neg(
    "ipneg2", "inner__neg__right",
    "The inner product with a negated right argument is the negative of the "
    "inner product.  Compare ~ ipsubdi .",
    True,
)

MB = "( M ` B )"
ip2neg = dict(
    label="ip2neg", lean="inner__neg__neg", module=BASIC,
    text="Negating both arguments does not change the inner product.  "
    "Compare ~ ipneg1 and ~ ipneg2 .",
    hyps=hyps("v h f m n z o"),
    concl=f"|- ( {P} -> ( ( M ` A ) ., {MB} ) = ( A ., B ) )",
    steps=common(P) + [
        ("mbi", "grpinvcl", "v m",
         f"|- ( ( W e. Grp /\\ B e. V ) -> {MB} e. V )"),
        ("mb", "syl2anc", "gw b mbi"),
        ("n1i", "ipneg1", "v h f m n z o",
         f"|- ( ( W e. PreHil /\\ A e. V /\\ {MB} e. V ) -> "
         f"( ( M ` A ) ., {MB} ) = ( N ` ( A ., {MB} ) ) )"),
        ("n1", "syl3anc", "w a mb n1i"),
        ("n2i", "ipneg2", "v h f m n z o",
         f"|- ( {P} -> ( A ., {MB} ) = ( N ` ( A ., B ) ) )"),
        ("n2", "fveq2d", "n2i",
         f"|- ( {P} -> ( N ` ( A ., {MB} ) ) = "
         f"( N ` ( N ` ( A ., B ) ) ) )"),
        ("nni", "grpinvinv", "eqk n",
         f"|- ( ( F e. Grp /\\ ( A ., B ) e. {KF} ) -> "
         f"( N ` ( N ` ( A ., B ) ) ) = ( A ., B ) )"),
        ("nn", "syl2anc", "gf ab nni"),
        ("qed", "3eqtrd", "n1 n2 nn"),
    ],
)

P2 = "( W e. PreHil /\\ A e. V )"
ipne0 = dict(
    label="ipne0", lean="inner__self__ne__zero", module=BASIC,
    text="The inner product of a vector with itself is nonzero iff the "
    "vector is nonzero.  Negated form of ~ ipeq0 .",
    hyps=hyps("v h f z o"),
    concl=f"|- ( {P2} -> ( ( A ., A ) =/= Z <-> A =/= .0. ) )",
    steps=[
        ("e", "ipeq0", "f h v z o",
         f"|- ( {P2} -> ( ( A ., A ) = Z <-> A = .0. ) )"),
        ("qed", "necon3bid", "e"),
    ],
)

SF = "( Scalar ` W )"
CJ = f"( *r ` {SF} )"
Q = f"( {P} /\\ x e. V )"
RA = "A. x e. V ( A ., x ) = ( B ., x )"
ip2eqr = dict(
    label="ip2eqr", lean="ext__iff__inner__right", module=BASIC,
    text="Two vectors are equal iff their inner products with every vector "
    "on the right are equal.  Compare ~ ip2eq .",
    hyps=[("h", HYPS["h"]), ("v", HYPS["v"])],
    concl=f"|- ( {P} -> ( A = B <-> {RA} ) )",
    dvlines=["$d x A $.", "$d x B $.", "$d x V $.", "$d x W $.",
             "$d x ., $."],
    steps=[
        ("eqf", "eqid", "", f"|- {SF} = {SF}"),
        ("eqc", "eqid", "", f"|- {CJ} = {CJ}"),
        ("w", "simpl1", "", f"|- ( {Q} -> W e. PreHil )"),
        ("a", "simpl2", "", f"|- ( {Q} -> A e. V )"),
        ("b", "simpl3", "", f"|- ( {Q} -> B e. V )"),
        ("x", "simpr", "", f"|- ( {Q} -> x e. V )"),
        ("cai", "ipcj", "eqf h v eqc",
         f"|- ( ( W e. PreHil /\\ A e. V /\\ x e. V ) -> "
         f"( {CJ} ` ( A ., x ) ) = ( x ., A ) )"),
        ("ca", "syl3anc", "w a x cai"),
        ("cbi", "ipcj", "eqf h v eqc",
         f"|- ( ( W e. PreHil /\\ B e. V /\\ x e. V ) -> "
         f"( {CJ} ` ( B ., x ) ) = ( x ., B ) )"),
        ("cb", "syl3anc", "w b x cbi"),
        ("bi", "eqeq12d", "ca cb",
         f"|- ( {Q} -> ( ( {CJ} ` ( A ., x ) ) = ( {CJ} ` ( B ., x ) ) "
         f"<-> ( x ., A ) = ( x ., B ) ) )"),
        ("fv", "fveq2", "",
         f"|- ( ( A ., x ) = ( B ., x ) -> ( {CJ} ` ( A ., x ) ) = "
         f"( {CJ} ` ( B ., x ) ) )"),
        ("im", "imbitrid", "fv bi",
         f"|- ( {Q} -> ( ( A ., x ) = ( B ., x ) -> "
         f"( x ., A ) = ( x ., B ) ) )"),
        ("ral", "ralimdva", "im",
         f"|- ( {P} -> ( {RA} -> A. x e. V ( x ., A ) = ( x ., B ) ) )"),
        ("e2", "ip2eq", "h v",
         f"|- ( {P} -> ( A = B <-> A. x e. V ( x ., A ) = ( x ., B ) ) )"),
        ("r2l", "sylibrd", "ral e2", f"|- ( {P} -> ( {RA} -> A = B ) )"),
        ("o1", "oveq1", "",
         "|- ( A = B -> ( A ., x ) = ( B ., x ) )"),
        ("o2", "ralrimivw", "o1", f"|- ( A = B -> {RA} )"),
        ("l2r", "a1i", "o2", f"|- ( {P} -> ( A = B -> {RA} ) )"),
        ("qed", "impbid", "l2r r2l"),
    ],
)

ALL = [ipneg1, ipneg2, ip2neg, ipne0, ip2eqr]
