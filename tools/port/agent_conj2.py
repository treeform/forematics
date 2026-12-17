"""Commutator elements, normal subgroups and the index.

Mathlib's commutator element ` g1 * g2 * g1^-1 * g2^-1 ` is written
` ( ( ( A .+ B ) .- A ) .- B ) ` , conjugation ` b * a * b^-1 ` is
` ( ( B .+ A ) .- B ) ` as in ~ conjghm , and the index is
` ( # ` ( X /. .~ ) ) ` .
"""
AUTHOR = "opus"
CMTR = "Mathlib.GroupTheory.Commutator.Basic"
SUBG = "Mathlib.Algebra.Group.Subgroup.Basic"
IDX = "Mathlib.GroupTheory.Index"
HX = ("x", "|- X = ( Base ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HM = ("m", "|- .- = ( -g ` G )")
HZ = ("z", "|- .0. = ( 0g ` G )")
HI = ("i", "|- I = ( invg ` G )")


def km(a, b, p=".+", m=".-"):
    """Returns the commutator element of ` a ` and ` b ` ."""
    return f"( ( ( {a} {p} {b} ) {m} {a} ) {m} {b} )"


def cj(a):
    """Returns the conjugate of ` a ` by ` A ` ."""
    return f"( ( A .+ {a} ) .- A )"


C2 = "( G e. Grp /\\ A e. X )"
C3 = "( G e. Grp /\\ A e. X /\\ B e. X )"
K = km("A", "B")
U = "( ( A .+ B ) .- A )"


def base3(c):
    """Returns the steps splitting a three part antecedent ` c ` ."""
    return [
        ("g", "simp1", "", f"|- ( {c} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {c} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {c} -> B e. X )"),
    ]


grpcmtreq0 = dict(
    label="grpcmtreq0", lean="commutatorElement__eq__one__iff__mul__comm",
    module=CMTR,
    text="The commutator element of two elements is zero iff they commute.",
    hyps=[HX, HP, HM, HZ],
    concl=f"|- ( {C3} -> ( {K} = .0. <-> ( A .+ B ) = ( B .+ A ) ) )",
    steps=base3(C3) + [
        ("ab0", "grpcl", "x p",
         f"|- ( {C3} -> ( A .+ B ) e. X )"),
        ("u0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ ( A .+ B ) e. X /\\ A e. X ) -> {U} e. X )"),
        ("u", "syl3anc", "g ab0 a u0"),
        ("e00", "grpsubeq0", "x z m",
         f"|- ( ( G e. Grp /\\ {U} e. X /\\ B e. X ) -> "
         f"( {K} = .0. <-> {U} = B ) )"),
        ("e0", "syl3anc", "g u b e00"),
        ("e10", "grpsubadd", "x p m",
         f"|- ( ( G e. Grp /\\ ( ( A .+ B ) e. X /\\ A e. X /\\ B e. X ) ) "
         f"-> ( {U} = B <-> ( B .+ A ) = ( A .+ B ) ) )"),
        ("e1", "syl13anc", "g ab0 a b e10"),
        ("e2", "eqcom", "",
         "|- ( ( B .+ A ) = ( A .+ B ) <-> ( A .+ B ) = ( B .+ A ) )"),
        ("e3", "bitrd", "e0 e1"),
        ("qed", "bitrdi", "e3 e2"),
    ],
)

grpcmtr0r = dict(
    label="grpcmtr0r", lean="commutatorElement__one__right", module=CMTR,
    text="The commutator element of an element and zero is zero.",
    hyps=[HX, HP, HM, HZ],
    concl=f"|- ( {C2} -> {km('A', '.0.')} = .0. )",
    steps=[
        ("g", "simpl", "", f"|- ( {C2} -> G e. Grp )"),
        ("r0", "grprid", "x p z", f"|- ( {C2} -> ( A .+ .0. ) = A )"),
        ("r1", "oveq1d", "r0",
         f"|- ( {C2} -> ( ( A .+ .0. ) .- A ) = ( A .- A ) )"),
        ("s0", "grpsubid", "x z m", f"|- ( {C2} -> ( A .- A ) = .0. )"),
        ("r2", "eqtrd", "r1 s0"),
        ("r3", "oveq1d", "r2",
         f"|- ( {C2} -> {km('A', '.0.')} = ( .0. .- .0. ) )"),
        ("z0", "grpidcl", "x z", "|- ( G e. Grp -> .0. e. X )"),
        ("z1", "syl", "g z0"),
        ("s10", "grpsubid", "x z m",
         "|- ( ( G e. Grp /\\ .0. e. X ) -> ( .0. .- .0. ) = .0. )"),
        ("s1", "syl2anc", "g z1 s10"),
        ("qed", "eqtrd", "r3 s1"),
    ],
)

grpcmtr0l = dict(
    label="grpcmtr0l", lean="commutatorElement__one__left", module=CMTR,
    text="The commutator element of zero and an element is zero.",
    hyps=[HX, HP, HM, HZ],
    concl=f"|- ( {C2} -> {km('.0.', 'A')} = .0. )",
    steps=[
        ("l0", "grplid", "x p z", f"|- ( {C2} -> ( .0. .+ A ) = A )"),
        ("l1", "oveq1d", "l0",
         f"|- ( {C2} -> ( ( .0. .+ A ) .- .0. ) = ( A .- .0. ) )"),
        ("s1", "grpsubid1", "x z m", f"|- ( {C2} -> ( A .- .0. ) = A )"),
        ("l2", "eqtrd", "l1 s1"),
        ("l3", "oveq1d", "l2",
         f"|- ( {C2} -> {km('.0.', 'A')} = ( A .- A ) )"),
        ("s0", "grpsubid", "x z m", f"|- ( {C2} -> ( A .- A ) = .0. )"),
        ("qed", "eqtrd", "l3 s0"),
    ],
)

grpcmtrid = dict(
    label="grpcmtrid", lean="commutatorElement__self", module=CMTR,
    text="The commutator element of an element with itself is zero.",
    hyps=[HX, HP, HM, HZ],
    concl=f"|- ( {C2} -> {km('A', 'A')} = .0. )",
    steps=[
        ("g", "simpl", "", f"|- ( {C2} -> G e. Grp )"),
        ("a", "simpr", "", f"|- ( {C2} -> A e. X )"),
        ("c0", "grppncan", "x p m",
         "|- ( ( G e. Grp /\\ A e. X /\\ A e. X ) -> "
         "( ( A .+ A ) .- A ) = A )"),
        ("c1", "syl3anc", "g a a c0"),
        ("c2", "oveq1d", "c1",
         f"|- ( {C2} -> {km('A', 'A')} = ( A .- A ) )"),
        ("s0", "grpsubid", "x z m", f"|- ( {C2} -> ( A .- A ) = .0. )"),
        ("qed", "eqtrd", "c2 s0"),
    ],
)

BA = "( B .+ A )"
AB = "( A .+ B )"
grpcmtrinv = dict(
    label="grpcmtrinv", lean="commutatorElement__inv", module=CMTR,
    text="The inverse of the commutator element of ` A ` and ` B ` is the "
    "commutator element of ` B ` and ` A ` .",
    hyps=[HX, HP, HM, HI],
    concl=f"|- ( {C3} -> ( I ` {K} ) = {km('B', 'A')} )",
    steps=base3(C3) + [
        ("ab", "grpcl", "x p", f"|- ( {C3} -> {AB} e. X )"),
        ("ba0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ B e. X /\\ A e. X ) -> {BA} e. X )"),
        ("ba", "syl3anc", "g b a ba0"),
        ("u0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {AB} e. X /\\ A e. X ) -> {U} e. X )"),
        ("u", "syl3anc", "g ab a u0"),
        ("s10", "grpinvsub", "x m i",
         f"|- ( ( G e. Grp /\\ {U} e. X /\\ B e. X ) -> "
         f"( I ` {K} ) = ( B .- {U} ) )"),
        ("s1", "syl3anc", "g u b s10"),
        ("s20", "grpsubsub", "x p m",
         f"|- ( ( G e. Grp /\\ ( B e. X /\\ {AB} e. X /\\ A e. X ) ) -> "
         f"( B .- {U} ) = ( B .+ ( A .- {AB} ) ) )"),
        ("s2", "syl13anc", "g b ab a s20"),
        ("s30", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( B e. X /\\ A e. X /\\ {AB} e. X ) ) -> "
         f"( {BA} .- {AB} ) = ( B .+ ( A .- {AB} ) ) )"),
        ("s3", "syl13anc", "g b a ab s30"),
        ("s40", "grpsubsub4", "x p m",
         f"|- ( ( G e. Grp /\\ ( {BA} e. X /\\ B e. X /\\ A e. X ) ) -> "
         f"{km('B', 'A')} = ( {BA} .- {AB} ) )"),
        ("s4", "syl13anc", "g ba b a s40"),
        ("e1", "eqtrd", "s1 s2"),
        ("e2", "eqtr4d", "e1 s3"),
        ("qed", "eqtr4d", "e2 s4"),
    ],
)

IB = "( I ` B )"
V = f"( A .+ {IB} )"
grpcmtrinvr = dict(
    label="grpcmtrinvr", lean="commutatorElement__inv__right", module=CMTR,
    text="The commutator element of ` A ` and the inverse of ` B ` is a "
    "conjugate of the commutator element of ` B ` and ` A ` .",
    hyps=[HX, HP, HM, HI],
    concl=f"|- ( {C3} -> {km('A', IB)} = ( ( {IB} .+ {km('B', 'A')} ) "
    f".+ B ) )",
    steps=base3(C3) + [
        ("ab", "grpcl", "x p", f"|- ( {C3} -> {AB} e. X )"),
        ("ba0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ B e. X /\\ A e. X ) -> {BA} e. X )"),
        ("ba", "syl3anc", "g b a ba0"),
        ("ib0", "grpinvcl", "x i",
         f"|- ( ( G e. Grp /\\ B e. X ) -> {IB} e. X )"),
        ("ib", "syl2anc", "g b ib0"),
        ("v0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ A e. X /\\ {IB} e. X ) -> {V} e. X )"),
        ("v", "syl3anc", "g a ib v0"),
        ("w0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {V} e. X /\\ A e. X ) -> "
         f"( {V} .- A ) e. X )"),
        ("w", "syl3anc", "g v a w0"),
        ("t1", "grpsubinv", "x p m i g w b",
         f"|- ( {C3} -> {km('A', IB)} = ( ( {V} .- A ) .+ B ) )"),
        ("d0", "grpsubval", "x p i m",
         f"|- ( ( A e. X /\\ B e. X ) -> ( A .- B ) = {V} )"),
        ("d1", "syl2anc", "a b d0"),
        ("d2", "oveq1d", "d1",
         f"|- ( {C3} -> ( ( A .- B ) .- A ) = ( {V} .- A ) )"),
        ("d30", "grpsubsub4", "x p m",
         f"|- ( ( G e. Grp /\\ ( A e. X /\\ B e. X /\\ A e. X ) ) -> "
         f"( ( A .- B ) .- A ) = ( A .- {AB} ) )"),
        ("d3", "syl13anc", "g a b a d30"),
        ("d4", "eqtr3d", "d2 d3"),
        ("k0", "grpsubsub4", "x p m",
         f"|- ( ( G e. Grp /\\ ( {BA} e. X /\\ B e. X /\\ A e. X ) ) -> "
         f"{km('B', 'A')} = ( {BA} .- {AB} ) )"),
        ("k1", "syl13anc", "g ba b a k0"),
        ("k2", "oveq2d", "k1",
         f"|- ( {C3} -> ( {IB} .+ {km('B', 'A')} ) = "
         f"( {IB} .+ ( {BA} .- {AB} ) ) )"),
        ("k30", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( {IB} e. X /\\ {BA} e. X /\\ {AB} e. X ) ) "
         f"-> ( ( {IB} .+ {BA} ) .- {AB} ) = ( {IB} .+ ( {BA} .- {AB} ) ) )"),
        ("k3", "syl13anc", "g ib ba ab k30"),
        ("k40", "grpinvmulcanl", "x p i",
         f"|- ( ( G e. Grp /\\ B e. X /\\ A e. X ) -> "
         f"( {IB} .+ {BA} ) = A )"),
        ("k4", "syl3anc", "g b a k40"),
        ("k5", "oveq1d", "k4",
         f"|- ( {C3} -> ( ( {IB} .+ {BA} ) .- {AB} ) = ( A .- {AB} ) )"),
        ("k6", "eqtr3d", "k3 k5"),
        ("k7", "eqtrd", "k2 k6"),
        ("e1", "eqtr4d", "d4 k7"),
        ("e2", "oveq1d", "e1",
         f"|- ( {C3} -> ( ( {V} .- A ) .+ B ) = "
         f"( ( {IB} .+ {km('B', 'A')} ) .+ B ) )"),
        ("qed", "eqtrd", "t1 e2"),
    ],
)

IA = "( I ` A )"
KBA = km("B", "A")
W = f"( {BA} .- B )"
grpcmtrinvl = dict(
    label="grpcmtrinvl", lean="commutatorElement__inv__left", module=CMTR,
    text="The commutator element of the inverse of ` A ` and ` B ` is a "
    "conjugate of the commutator element of ` B ` and ` A ` .",
    hyps=[HX, HP, HM, HI],
    concl=f"|- ( {C3} -> {km(IA, 'B')} = ( ( {IA} .+ {KBA} ) .+ A ) )",
    steps=base3(C3) + [
        ("ia0", "grpinvcl", "x i",
         f"|- ( ( G e. Grp /\\ A e. X ) -> {IA} e. X )"),
        ("ia", "syl2anc", "g a ia0"),
        ("v0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ {IA} e. X /\\ B e. X ) -> "
         f"( {IA} .+ B ) e. X )"),
        ("v", "syl3anc", "g ia b v0"),
        ("ba0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ B e. X /\\ A e. X ) -> {BA} e. X )"),
        ("ba", "syl3anc", "g b a ba0"),
        ("w0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {BA} e. X /\\ B e. X ) -> {W} e. X )"),
        ("w", "syl3anc", "g ba b w0"),
        ("t1", "grpsubinv", "x p m i g v a",
         f"|- ( {C3} -> ( ( {IA} .+ B ) .- {IA} ) = "
         f"( ( {IA} .+ B ) .+ A ) )"),
        ("t20", "grpass", "x p",
         f"|- ( ( G e. Grp /\\ ( {IA} e. X /\\ B e. X /\\ A e. X ) ) -> "
         f"( ( {IA} .+ B ) .+ A ) = ( {IA} .+ {BA} ) )"),
        ("t2", "syl13anc", "g ia b a t20"),
        ("t3", "eqtrd", "t1 t2"),
        ("t4", "oveq1d", "t3",
         f"|- ( {C3} -> {km(IA, 'B')} = ( ( {IA} .+ {BA} ) .- B ) )"),
        ("t50", "grpaddsubass", "x p m",
         f"|- ( ( G e. Grp /\\ ( {IA} e. X /\\ {BA} e. X /\\ B e. X ) ) "
         f"-> ( ( {IA} .+ {BA} ) .- B ) = ( {IA} .+ {W} ) )"),
        ("t5", "syl13anc", "g ia ba b t50"),
        ("t6", "eqtrd", "t4 t5"),
        ("k0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {W} e. X /\\ A e. X ) -> {KBA} e. X )"),
        ("k", "syl3anc", "g w a k0"),
        ("r10", "grpass", "x p",
         f"|- ( ( G e. Grp /\\ ( {IA} e. X /\\ {KBA} e. X /\\ A e. X ) ) "
         f"-> ( ( {IA} .+ {KBA} ) .+ A ) = ( {IA} .+ ( {KBA} .+ A ) ) )"),
        ("r1", "syl13anc", "g ia k a r10"),
        ("r20", "grpnpcan", "x p m",
         f"|- ( ( G e. Grp /\\ {W} e. X /\\ A e. X ) -> "
         f"( {KBA} .+ A ) = {W} )"),
        ("r2", "syl3anc", "g w a r20"),
        ("r3", "oveq2d", "r2",
         f"|- ( {C3} -> ( {IA} .+ ( {KBA} .+ A ) ) = ( {IA} .+ {W} ) )"),
        ("r4", "eqtrd", "r1 r3"),
        ("qed", "eqtr4d", "t6 r4"),
    ],
)

FH = "F e. ( G GrpHom H )"
CF = f"( {FH} /\\ A e. X /\\ B e. X )"
FA, FB = "( F ` A )", "( F ` B )"
ghmcmtr = dict(
    label="ghmcmtr", lean="map__commutatorElement", module=CMTR,
    text="A group homomorphism maps a commutator element to the commutator "
    "element of the images.",
    hyps=[HX, HP, HM, ("q", "|- .+^ = ( +g ` H )"),
          ("n", "|- N = ( -g ` H )")],
    concl=f"|- ( {CF} -> ( F ` {K} ) = {km(FA, FB, '.+^', 'N')} )",
    steps=[
        ("f", "simp1", "", f"|- ( {CF} -> {FH} )"),
        ("a", "simp2", "", f"|- ( {CF} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {CF} -> B e. X )"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> G e. Grp )"),
        ("g", "syl", "f g0"),
        ("ab0", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> {AB} e. X )"),
        ("ab", "syl3anc", "g a b ab0"),
        ("u0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ {AB} e. X /\\ A e. X ) -> {U} e. X )"),
        ("u", "syl3anc", "g ab a u0"),
        ("s10", "ghmsub", "x m n",
         f"|- ( ( {FH} /\\ {U} e. X /\\ B e. X ) -> ( F ` {K} ) = "
         f"( ( F ` {U} ) N {FB} ) )"),
        ("s1", "syl3anc", "f u b s10"),
        ("s20", "ghmsub", "x m n",
         f"|- ( ( {FH} /\\ {AB} e. X /\\ A e. X ) -> ( F ` {U} ) = "
         f"( ( F ` {AB} ) N {FA} ) )"),
        ("s2", "syl3anc", "f ab a s20"),
        ("s30", "ghmlin", "x p q",
         f"|- ( ( {FH} /\\ A e. X /\\ B e. X ) -> ( F ` {AB} ) = "
         f"( {FA} .+^ {FB} ) )"),
        ("s31", "oveq1d", "s30",
         f"|- ( {CF} -> ( ( F ` {AB} ) N {FA} ) = "
         f"( ( {FA} .+^ {FB} ) N {FA} ) )"),
        ("e1", "eqtrd", "s2 s31"),
        ("e2", "oveq1d", "e1",
         f"|- ( {CF} -> ( ( F ` {U} ) N {FB} ) = "
         f"{km(FA, FB, '.+^', 'N')} )"),
        ("qed", "eqtrd", "s1 e2"),
    ],
)

MPT = "( x e. X |-> ( ( A .+ x ) .- A ) )"
C4 = "( G e. Grp /\\ A e. X /\\ ( B e. X /\\ C e. X ) )"


def evaluate(tag, v):
    """Returns steps evaluating the conjugation map at ` v ` ."""
    return [
        (tag + "1", "oveq2", "",
         f"|- ( x = {v} -> ( A .+ x ) = ( A .+ {v} ) )"),
        (tag + "2", "oveq1d", tag + "1",
         f"|- ( x = {v} -> ( ( A .+ x ) .- A ) = {cj(v)} )"),
        (tag + "3", "ovex", "", f"|- {cj(v)} e. _V"),
        (tag + "4", "fvmpt", f"{tag}2 fe {tag}3",
         f"|- ( {v} e. X -> ( {MPT} ` {v} ) = {cj(v)} )"),
    ]


KBC = km("B", "C")
FBc, FCc = f"( {MPT} ` B )", f"( {MPT} ` C )"
conjcmtr = dict(
    label="conjcmtr", lean="conjugate__commutatorElement", module=CMTR,
    text="A conjugate of a commutator element is the commutator element of "
    "the conjugates.",
    hyps=[HX, HP, HM],
    concl=f"|- ( {C4} -> {cj(KBC)} = {km(cj('B'), cj('C'))} )",
    steps=[
        ("g", "simp1", "", f"|- ( {C4} -> G e. Grp )"),
        ("a", "simp2", "", f"|- ( {C4} -> A e. X )"),
        ("b", "simp3l", "", f"|- ( {C4} -> B e. X )"),
        ("c", "simp3r", "", f"|- ( {C4} -> C e. X )"),
        ("fe", "eqid", "", f"|- {MPT} = {MPT}"),
        ("h0", "conjghm", "x p m fe",
         f"|- ( ( G e. Grp /\\ A e. X ) -> ( {MPT} e. ( G GrpHom G ) /\\ "
         f"{MPT} : X -1-1-onto-> X ) )"),
        ("h1", "simpld", "h0"),
        ("h", "syl2anc", "g a h1"),
        ("bc0", "grpcl", "x p",
         "|- ( ( G e. Grp /\\ B e. X /\\ C e. X ) -> ( B .+ C ) e. X )"),
        ("bc", "syl3anc", "g b c bc0"),
        ("w0", "grpsubcl", "x m",
         "|- ( ( G e. Grp /\\ ( B .+ C ) e. X /\\ B e. X ) -> "
         "( ( B .+ C ) .- B ) e. X )"),
        ("w", "syl3anc", "g bc b w0"),
        ("k0", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ ( ( B .+ C ) .- B ) e. X /\\ C e. X ) -> "
         f"{KBC} e. X )"),
        ("k", "syl3anc", "g w c k0"),
        ("m0", "ghmcmtr", "x p m p m",
         f"|- ( ( {MPT} e. ( G GrpHom G ) /\\ B e. X /\\ C e. X ) -> "
         f"( {MPT} ` {KBC} ) = {km(FBc, FCc)} )"),
        ("m", "syl3anc", "h b c m0"),
    ]
    + evaluate("ek", KBC)
    + evaluate("eb", "B")
    + evaluate("ec", "C")
    + [
        ("k1", "syl", "k ek4"),
        ("b1", "syl", "b eb4"),
        ("c1", "syl", "c ec4"),
        ("r1", "oveq12d", "b1 c1",
         f"|- ( {C4} -> ( {FBc} .+ {FCc} ) = ( {cj('B')} .+ {cj('C')} ) )"),
        ("r2", "oveq12d", "r1 b1",
         f"|- ( {C4} -> ( ( {FBc} .+ {FCc} ) .- {FBc} ) = "
         f"( ( {cj('B')} .+ {cj('C')} ) .- {cj('B')} ) )"),
        ("r3", "oveq12d", "r2 c1",
         f"|- ( {C4} -> {km(FBc, FCc)} = {km(cj('B'), cj('C'))} )"),
        ("qed", "3eqtr3d", "m k1 r3"),
    ],
    dvlines=[f"$d x {v} $." for v in ("A", "B", "C", "G", "X", ".+", ".-")],
)

N2 = "( S e. ( NrmSGrp ` G ) /\\ T e. ( NrmSGrp ` G ) )"
BG = "( Base ` G )"
nsgin = dict(
    label="nsgin", lean="Subgroup.normal__inf__normal", module=SUBG,
    text="The intersection of two normal subgroups is a normal subgroup.",
    hyps=[],
    concl=f"|- ( {N2} -> ( S i^i T ) e. ( NrmSGrp ` G ) )",
    steps=[
        ("s", "simpl", "", f"|- ( {N2} -> S e. ( NrmSGrp ` G ) )"),
        ("t", "simpr", "", f"|- ( {N2} -> T e. ( NrmSGrp ` G ) )"),
        ("s0", "nsgsubg", "",
         "|- ( S e. ( NrmSGrp ` G ) -> S e. ( SubGrp ` G ) )"),
        ("g0", "subgrcl", "", "|- ( S e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g1", "syl", "s s0"),
        ("g", "syl", "g1 g0"),
        ("be", "eqid", "", f"|- {BG} = {BG}"),
        ("a0", "nsgacs", "be",
         f"|- ( G e. Grp -> ( NrmSGrp ` G ) e. ( ACS ` {BG} ) )"),
        ("m0", "acsmre", "",
         f"|- ( ( NrmSGrp ` G ) e. ( ACS ` {BG} ) -> "
         f"( NrmSGrp ` G ) e. ( Moore ` {BG} ) )"),
        ("m1", "syl", "g a0"),
        ("m", "syl", "m1 m0"),
        ("i0", "mreincl", "",
         f"|- ( ( ( NrmSGrp ` G ) e. ( Moore ` {BG} ) /\\ "
         f"S e. ( NrmSGrp ` G ) /\\ T e. ( NrmSGrp ` G ) ) -> "
         f"( S i^i T ) e. ( NrmSGrp ` G ) )"),
        ("qed", "syl3anc", "m s t i0"),
    ],
)

NS = "( NrmSGrp ` G )"
N3 = f"( S C_ {NS} /\\ S =/= (/) )"
nsgint = dict(
    label="nsgint", lean="Subgroup.normal__iInf__normal", module=SUBG,
    text="The intersection of a nonempty collection of normal subgroups is a "
    "normal subgroup.  Mathlib states it for an indexed family.  Compare "
    "~ subgint .",
    hyps=[],
    concl=f"|- ( {N3} -> |^| S e. {NS} )",
    steps=[
        ("n0", "ssn0", "", f"|- ( {N3} -> {NS} =/= (/) )"),
        ("n1", "n0", "", f"|- ( {NS} =/= (/) <-> E. x x e. {NS} )"),
        ("c1", "nsgsubg", "", f"|- ( x e. {NS} -> x e. ( SubGrp ` G ) )"),
        ("c2", "subgrcl", "", "|- ( x e. ( SubGrp ` G ) -> G e. Grp )"),
        ("c3", "syl", "c1 c2"),
        ("c4", "exlimiv", "c3", f"|- ( E. x x e. {NS} -> G e. Grp )"),
        ("c5", "sylbi", "n1 c4"),
        ("g", "syl", "n0 c5"),
        ("be", "eqid", "", f"|- {BG} = {BG}"),
        ("a0", "nsgacs", "be",
         f"|- ( G e. Grp -> {NS} e. ( ACS ` {BG} ) )"),
        ("m0", "acsmre", "",
         f"|- ( {NS} e. ( ACS ` {BG} ) -> {NS} e. ( Moore ` {BG} ) )"),
        ("m1", "syl", "g a0"),
        ("m", "syl", "m1 m0"),
        ("s", "simpl", "", f"|- ( {N3} -> S C_ {NS} )"),
        ("t", "simpr", "", f"|- ( {N3} -> S =/= (/) )"),
        ("i0", "mreintcl", "",
         f"|- ( ( {NS} e. ( Moore ` {BG} ) /\\ S C_ {NS} /\\ "
         f"S =/= (/) ) -> |^| S e. {NS} )"),
        ("qed", "syl3anc", "m s t i0"),
    ],
    dvlines=["$d x G $."],
)


QS = "( X /. .~ )"
HQ = f"( # ` {QS} )"
HXR = ("x", "|- X = ( Base ` G )")
HR = ("r", "|- .~ = ( G ~QG Y )")
PF = f"( Y e. ( SubGrp ` G ) /\\ {QS} e. Fin )"
lagidxne0 = dict(
    label="lagidxne0", lean="Subgroup.index__ne__zero__of__finite",
    module=IDX,
    text="The index of a subgroup with finitely many cosets is not zero.",
    hyps=[HXR, HR],
    concl=f"|- ( {PF} -> {HQ} =/= 0 )",
    steps=[
        ("s", "simpl", "", f"|- ( {PF} -> Y e. ( SubGrp ` G ) )"),
        ("f", "simpr", "", f"|- ( {PF} -> {QS} e. Fin )"),
        ("g0", "subgrcl", "", "|- ( Y e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "s g0"),
        ("ze", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
        ("z0", "grpidcl", "x ze", "|- ( G e. Grp -> ( 0g ` G ) e. X )"),
        ("z", "syl", "g z0"),
        ("rv0", "ovex", "", "|- ( G ~QG Y ) e. _V"),
        ("rv", "eqeltri", "r rv0", "|- .~ e. _V"),
        ("e0", "ecelqsi", "rv",
         f"|- ( ( 0g ` G ) e. X -> [ ( 0g ` G ) ] .~ e. {QS} )"),
        ("e", "syl", "z e0"),
        ("ne", "ne0d", "e"),
        ("h0", "hashnncl", "",
         f"|- ( {QS} e. Fin -> ( {HQ} e. NN <-> {QS} =/= (/) ) )"),
        ("h1", "syl", "f h0"),
        ("h", "mpbird", "ne h1"),
        ("qed", "nnne0d", "h"),
    ],
)

PG = f"( Y e. ( SubGrp ` G ) /\\ {QS} e. Fin /\\ Y =/= X )"
lagidxgt1 = dict(
    label="lagidxgt1", lean="Subgroup.one__lt__index__of__ne__top",
    module=IDX,
    text="The index of a proper subgroup with finitely many cosets is "
    "greater than one.",
    hyps=[HXR, HR],
    concl=f"|- ( {PG} -> 1 < {HQ} )",
    steps=[
        ("s", "simp1", "", f"|- ( {PG} -> Y e. ( SubGrp ` G ) )"),
        ("f", "simp2", "", f"|- ( {PG} -> {QS} e. Fin )"),
        ("ne", "simp3", "", f"|- ( {PG} -> Y =/= X )"),
        ("n0", "lagidxne0", "x r", f"|- ( {PF} -> {HQ} =/= 0 )"),
        ("n", "syl2anc", "s f n0"),
        ("c0", "hashcl", "", f"|- ( {QS} e. Fin -> {HQ} e. NN0 )"),
        ("c", "syl", "f c0"),
        ("nb", "elnnne0", "",
         f"|- ( {HQ} e. NN <-> ( {HQ} e. NN0 /\\ {HQ} =/= 0 ) )"),
        ("nn", "sylanbrc", "c n nb"),
        ("e0", "lagidxeq1", "x r",
         f"|- ( Y e. ( SubGrp ` G ) -> ( {HQ} = 1 <-> Y = X ) )"),
        ("e1", "syl", "s e0"),
        ("e2", "necon3bid", "e1"),
        ("e", "mpbird", "ne e2"),
        ("ub", "eluz2b3", "",
         f"|- ( {HQ} e. ( ZZ>= ` 2 ) <-> ( {HQ} e. NN /\\ {HQ} =/= 1 ) )"),
        ("u", "sylanbrc", "nn e ub"),
        ("qed0", "eluz2gt1", "",
         f"|- ( {HQ} e. ( ZZ>= ` 2 ) -> 1 < {HQ} )"),
        ("qed", "syl", "u qed0"),
    ],
)

HXX, HY, HZZ = "( # ` X )", "( # ` Y )", "( # ` Z )"
QY = "( # ` ( X /. ( G ~QG Y ) ) )"
QZ = "( # ` ( X /. ( G ~QG Z ) ) )"
PS = ("( ( Y e. ( SubGrp ` G ) /\\ Z e. ( SubGrp ` G ) ) /\\ "
      "( Y C_ Z /\\ X e. Fin ) )")


def common():
    """Returns the shared steps of ~ lagidxss and ~ lagidxle ."""
    return [
        ("y", "simpll", "", f"|- ( {PS} -> Y e. ( SubGrp ` G ) )"),
        ("z", "simplr", "", f"|- ( {PS} -> Z e. ( SubGrp ` G ) )"),
        ("yz", "simprl", "", f"|- ( {PS} -> Y C_ Z )"),
        ("f", "simprr", "", f"|- ( {PS} -> X e. Fin )"),
        ("zs0", "subgss", "x", "|- ( Z e. ( SubGrp ` G ) -> Z C_ X )"),
        ("zs", "syl", "z zs0"),
        ("zf0", "ssfi", "", "|- ( ( X e. Fin /\\ Z C_ X ) -> Z e. Fin )"),
        ("zf", "syl2anc", "f zs zf0"),
        ("yf0", "ssfi", "", "|- ( ( Z e. Fin /\\ Y C_ Z ) -> Y e. Fin )"),
        ("yf", "syl2anc", "zf yz yf0"),
        ("ze", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
        ("y00", "subg0cl", "ze",
         "|- ( Y e. ( SubGrp ` G ) -> ( 0g ` G ) e. Y )"),
        ("y01", "syl", "y y00"),
        ("yne", "ne0d", "y01"),
        ("yn0", "hashnncl", "",
         f"|- ( Y e. Fin -> ( {HY} e. NN <-> Y =/= (/) ) )"),
        ("yn1", "syl", "yf yn0"),
        ("yn", "mpbird", "yne yn1"),
        ("ry", "eqid", "", "|- ( G ~QG Y ) = ( G ~QG Y )"),
        ("dy0", "lagidxdiv", "x ry",
         f"|- ( ( Y e. ( SubGrp ` G ) /\\ X e. Fin ) -> "
         f"{QY} = ( {HXX} / {HY} ) )"),
        ("dy", "syl2anc", "y f dy0"),
    ]


lagidxss = dict(
    label="lagidxss", lean="Subgroup.index__dvd__of__le", module=IDX,
    text="In a finite group, the index of a larger subgroup divides the "
    "index of a smaller one.  Mathlib does not assume finiteness.",
    hyps=[HXR],
    concl=f"|- ( {PS} -> {QZ} || {QY} )",
    steps=common() + [
        ("z00", "subg0cl", "ze",
         "|- ( Z e. ( SubGrp ` G ) -> ( 0g ` G ) e. Z )"),
        ("z01", "syl", "z z00"),
        ("zne", "ne0d", "z01"),
        ("zn0", "hashnncl", "",
         f"|- ( Z e. Fin -> ( {HZZ} e. NN <-> Z =/= (/) ) )"),
        ("zn1", "syl", "zf zn0"),
        ("zn", "mpbird", "zne zn1"),
        ("rz", "eqid", "", "|- ( G ~QG Z ) = ( G ~QG Z )"),
        ("dz0", "lagidxdiv", "x rz",
         f"|- ( ( Z e. ( SubGrp ` G ) /\\ X e. Fin ) -> "
         f"{QZ} = ( {HXX} / {HZZ} ) )"),
        ("dz", "syl2anc", "z f dz0"),
        ("dv0", "lagsubgss", "",
         f"|- ( ( ( Y e. ( SubGrp ` G ) /\\ Z e. ( SubGrp ` G ) ) /\\ "
         f"( Y C_ Z /\\ Z e. Fin ) ) -> {HY} || {HZZ} )"),
        ("dv", "syl22anc", "y z yz zf dv0"),
        ("k0", "dvdsval2", "",
         f"|- ( ( {HY} e. ZZ /\\ {HY} =/= 0 /\\ {HZZ} e. ZZ ) -> "
         f"( {HY} || {HZZ} <-> ( {HZZ} / {HY} ) e. ZZ ) )"),
        ("yz1", "nnzd", "yn"),
        ("yz2", "nnne0d", "yn"),
        ("zz1", "nnzd", "zn"),
        ("k1", "syl3anc", "yz1 yz2 zz1 k0"),
        ("k", "mpbid", "dv k1"),
        ("q0", "lagidxdvds", "x rz",
         f"|- ( ( Z e. ( SubGrp ` G ) /\\ X e. Fin ) -> {QZ} || {HXX} )"),
        ("q1", "syl2anc", "z f q0"),
        ("q2", "dvdszrcl", "",
         f"|- ( {QZ} || {HXX} -> ( {QZ} e. ZZ /\\ {HXX} e. ZZ ) )"),
        ("q3", "syl", "q1 q2"),
        ("q", "simpld", "q3"),
        ("m0", "dvdsmul1", "",
         f"|- ( ( {QZ} e. ZZ /\\ ( {HZZ} / {HY} ) e. ZZ ) -> "
         f"{QZ} || ( {QZ} x. ( {HZZ} / {HY} ) ) )"),
        ("m", "syl2anc", "q k m0"),
        ("xc0", "hashcl", "", f"|- ( X e. Fin -> {HXX} e. NN0 )"),
        ("xc1", "syl", "f xc0"),
        ("xc", "nn0cnd", "xc1"),
        ("zc", "nncnd", "zn"),
        ("zc1", "nnne0d", "zn"),
        ("yc", "nncnd", "yn"),
        ("c0", "dmdcan2d", "xc zc yc zc1 yz2",
         f"|- ( {PS} -> ( ( {HXX} / {HZZ} ) x. ( {HZZ} / {HY} ) ) = "
         f"( {HXX} / {HY} ) )"),
        ("c1", "oveq1d", "dz",
         f"|- ( {PS} -> ( {QZ} x. ( {HZZ} / {HY} ) ) = "
         f"( ( {HXX} / {HZZ} ) x. ( {HZZ} / {HY} ) ) )"),
        ("c2", "eqtrd", "c1 c0"),
        ("c3", "eqtr4d", "c2 dy"),
        ("qed", "breqtrd", "m c3"),
    ],
)

lagidxle = dict(
    label="lagidxle", lean="Subgroup.index__antitone", module=IDX,
    text="In a finite group, the index of a larger subgroup is at most the "
    "index of a smaller one.",
    hyps=[HXR],
    concl=f"|- ( {PS} -> {QZ} <_ {QY} )",
    steps=common() + [
        ("d", "lagidxss", "x", f"|- ( {PS} -> {QZ} || {QY} )"),
        ("d1", "dvdszrcl", "",
         f"|- ( {QZ} || {QY} -> ( {QZ} e. ZZ /\\ {QY} e. ZZ ) )"),
        ("d2", "syl", "d d1"),
        ("q", "simpld", "d2"),
        ("g0", "subgrcl", "", "|- ( Y e. ( SubGrp ` G ) -> G e. Grp )"),
        ("g", "syl", "y g0"),
        ("xn", "hashfingrpnn", "x g f", f"|- ( {PS} -> {HXX} e. NN )"),
        ("l0", "lagsubg", "x",
         f"|- ( ( Y e. ( SubGrp ` G ) /\\ X e. Fin ) -> {HY} || {HXX} )"),
        ("l", "syl2anc", "y f l0"),
        ("v0", "nndivdvds", "",
         f"|- ( ( {HXX} e. NN /\\ {HY} e. NN ) -> "
         f"( {HY} || {HXX} <-> ( {HXX} / {HY} ) e. NN ) )"),
        ("v1", "syl2anc", "xn yn v0"),
        ("v", "mpbid", "l v1"),
        ("yq", "eqeltrd", "dy v"),
        ("le0", "dvdsle", "",
         f"|- ( ( {QZ} e. ZZ /\\ {QY} e. NN ) -> ( {QZ} || {QY} -> "
         f"{QZ} <_ {QY} ) )"),
        ("le1", "syl2anc", "q yq le0"),
        ("qed", "mpd", "d le1"),
    ],
)

ALL = [grpcmtreq0, grpcmtr0r, grpcmtr0l, grpcmtrid, grpcmtrinv, grpcmtrinvr,
       grpcmtrinvl, ghmcmtr, conjcmtr, nsgin, nsgint, lagidxne0, lagidxgt1,
       lagidxss, lagidxle]
