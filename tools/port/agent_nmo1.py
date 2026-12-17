"""Operator norm of bounded group homomorphisms, from Mathlib."""
AUTHOR = "opus"
OB = "Mathlib.Analysis.Normed.Operator.Basic"
CLM = "ContinuousLinearMap."
HN = ("n", "|- N = ( S normOp T )")
HV = ("v", "|- V = ( Base ` S )")
HL = ("l", "|- L = ( norm ` S )")
HM = ("m", "|- M = ( norm ` T )")
FN = "F e. ( S NGHom T )"
NG3 = "( S e. NrmGrp /\\ T e. NrmGrp /\\ F e. ( S GrpHom T ) )"
MFX = "( M ` ( F ` X ) )"
EQS = {
    "tb": "|- ( Base ` T ) = ( Base ` T )",
    "sb": "|- ( Base ` S ) = ( Base ` S )",
    "esn": "|- ( norm ` S ) = ( norm ` S )",
    "emt": "|- ( norm ` T ) = ( norm ` T )",
    "sz": "|- ( 0g ` S ) = ( 0g ` S )",
    "tz": "|- ( 0g ` T ) = ( 0g ` T )",
}


def eqids(*names):
    """Returns eqid steps for structure components not in the statement."""
    return [(n, "eqid", "", EQS[n]) for n in names]


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    items = [f"$d {' '.join(bound)} {v} $." for v in names]
    if len(bound) > 1:
        items.append(f"$d {' '.join(bound)} $.")
    out = [items[0]]
    for item in items[1:]:
        if len(out[-1]) + len(item) + 6 <= 79:
            out[-1] += "  " + item
        else:
            out.append(item)
    return out


def via(name, ref, hyps, formula, args, comb):
    """Returns a closed lemma instance and its application."""
    return [(name + "i", ref, hyps, formula), (name, comb, f"{args} {name}i")]


def rcl(f="f", nn="N"):
    """Returns steps getting S, T, the group homomorphism and the norm."""
    return (
        via("s", "nghmrcl1", "", f"|- ( {FN} -> S e. NrmGrp )", f, "syl")
        + via("t", "nghmrcl2", "", f"|- ( {FN} -> T e. NrmGrp )", f, "syl")
        + via("g", "nghmghm", "", f"|- ( {FN} -> F e. ( S GrpHom T ) )", f,
              "syl")
    )


# nmoile3: le_of_opNorm_le_of_le.
P1 = (f"( ( {FN} /\\ X e. V ) /\\ ( A e. RR /\\ B e. RR ) /\\ "
      "( ( N ` F ) <_ A /\\ ( L ` X ) <_ B ) )")
nmoile3 = dict(
    label="nmoile3", lean=CLM + "le__of__opNorm__le__of__le", module=OB,
    text="Bound on the norm of the image of a vector under a bounded group "
    "homomorphism, from bounds on the operator norm and on the norm of the "
    "vector.  Compare ~ nmoi .",
    hyps=[HN, HV, HL, HM],
    concl=f"|- ( {P1} -> {MFX} <_ ( A x. B ) )",
    steps=[
        ("fx", "simp1", "", f"|- ( {P1} -> ( {FN} /\\ X e. V ) )"),
        ("f", "simpld", "fx"),
        ("x", "simprd", "fx"),
        ("ab", "simp2", "", f"|- ( {P1} -> ( A e. RR /\\ B e. RR ) )"),
        ("a", "simpld", "ab"),
        ("b", "simprd", "ab"),
        ("le", "simp3", "",
         f"|- ( {P1} -> ( ( N ` F ) <_ A /\\ ( L ` X ) <_ B ) )"),
        ("fa", "simpld", "le"),
        ("xb", "simprd", "le"),
    ] + rcl()
    + via("nf", "nghmcl", "n", f"|- ( {FN} -> ( N ` F ) e. RR )", "f", "syl")
    + via("n0", "nmoge0", "n", f"|- ( {NG3} -> 0 <_ ( N ` F ) )", "s t g",
          "syl3anc")
    + via("lx", "nmcl", "v l",
          "|- ( ( S e. NrmGrp /\\ X e. V ) -> ( L ` X ) e. RR )", "s x",
          "syl2anc")
    + via("l0", "nmge0", "v l",
          "|- ( ( S e. NrmGrp /\\ X e. V ) -> 0 <_ ( L ` X ) )", "s x",
          "syl2anc")
    + via("o", "nmoi", "n v l m",
          f"|- ( ( {FN} /\\ X e. V ) -> {MFX} <_ "
          "( ( N ` F ) x. ( L ` X ) ) )", "f x", "syl2anc")
    + eqids("tb")
    + via("ff", "ghmf", "v tb",
          "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )", "g", "syl")
    + [("fxw", "ffvelcdmd", "ff x")]
    + via("mf", "nmcl", "tb m",
          "|- ( ( T e. NrmGrp /\\ ( F ` X ) e. ( Base ` T ) ) -> "
          f"{MFX} e. RR )", "t fxw", "syl2anc")
    + [
        ("m2", "lemul12ad", "nf a lx b n0 l0 fa xb"),
        ("r1", "remulcld", "nf lx"),
        ("r2", "remulcld", "a b"),
        ("qed", "letrd", "mf r1 r2 o m2"),
    ],
)


def le3(a, b):
    """Returns the instance of nmoile3 for the bounds a and b."""
    return (
        "|- ( ( ( F e. ( S NGHom T ) /\\ X e. V ) /\\ "
        f"( {a} e. RR /\\ {b} e. RR ) /\\ ( ( N ` F ) <_ {a} /\\ "
        f"( L ` X ) <_ {b} ) ) -> {MFX} <_ ( {a} x. {b} ) )"
    )


# nmoile: le_opNorm_of_le.
P2 = f"( ( {FN} /\\ X e. V ) /\\ ( A e. RR /\\ ( L ` X ) <_ A ) )"
nmoile = dict(
    label="nmoile", lean=CLM + "le__opNorm__of__le", module=OB,
    text="Bound on the norm of the image of a vector under a bounded group "
    "homomorphism, from a bound on the norm of the vector.  Compare "
    "~ nmoi .",
    hyps=[HN, HV, HL, HM],
    concl=f"|- ( {P2} -> {MFX} <_ ( ( N ` F ) x. A ) )",
    steps=[
        ("fx", "simpl", "", f"|- ( {P2} -> ( {FN} /\\ X e. V ) )"),
        ("f", "simpld", "fx"),
        ("ab", "simpr", "", f"|- ( {P2} -> ( A e. RR /\\ ( L ` X ) <_ A ) )"),
        ("a", "simpld", "ab"),
        ("xa", "simprd", "ab"),
    ] + via("nf", "nghmcl", "n", f"|- ( {FN} -> ( N ` F ) e. RR )", "f",
            "syl")
    + [
        ("le", "leidd", "nf"),
        ("c2", "jca", "nf a"),
        ("c3", "jca", "le xa"),
        ("qi", "nmoile3", "n v l m", le3("( N ` F )", "A")),
        ("qed", "syl3anc", "fx c2 c3 qi"),
    ],
)

# nmoile2: le_of_opNorm_le.
P3 = f"( ( {FN} /\\ X e. V ) /\\ ( A e. RR /\\ ( N ` F ) <_ A ) )"
nmoile2 = dict(
    label="nmoile2", lean=CLM + "le__of__opNorm__le", module=OB,
    text="Bound on the norm of the image of a vector under a bounded group "
    "homomorphism, from a bound on the operator norm.  Compare ~ nmoi .",
    hyps=[HN, HV, HL, HM],
    concl=f"|- ( {P3} -> {MFX} <_ ( A x. ( L ` X ) ) )",
    steps=[
        ("fx", "simpl", "", f"|- ( {P3} -> ( {FN} /\\ X e. V ) )"),
        ("f", "simpld", "fx"),
        ("x", "simprd", "fx"),
        ("ab", "simpr", "", f"|- ( {P3} -> ( A e. RR /\\ ( N ` F ) <_ A ) )"),
        ("a", "simpld", "ab"),
        ("fa", "simprd", "ab"),
    ] + via("s", "nghmrcl1", "", f"|- ( {FN} -> S e. NrmGrp )", "f", "syl")
    + via("lx", "nmcl", "v l",
          "|- ( ( S e. NrmGrp /\\ X e. V ) -> ( L ` X ) e. RR )", "s x",
          "syl2anc")
    + [
        ("le", "leidd", "lx"),
        ("c2", "jca", "a lx"),
        ("c3", "jca", "fa le"),
        ("qi", "nmoile3", "n v l m", le3("A", "( L ` X )")),
        ("qed", "syl3anc", "fx c2 c3 qi"),
    ],
)

# nmoile1: unit_le_opNorm.
P4 = f"( ( {FN} /\\ X e. V ) /\\ ( L ` X ) <_ 1 )"
nmoile1 = dict(
    label="nmoile1", lean=CLM + "unit__le__opNorm", module=OB,
    text="A bounded group homomorphism maps a vector of norm at most one to "
    "a vector of norm at most the operator norm.  Compare ~ nmoi .",
    hyps=[HN, HV, HL, HM],
    concl=f"|- ( {P4} -> {MFX} <_ ( N ` F ) )",
    steps=[
        ("fx", "simpl", "", f"|- ( {P4} -> ( {FN} /\\ X e. V ) )"),
        ("f", "simpld", "fx"),
        ("x1", "simpr", "", f"|- ( {P4} -> ( L ` X ) <_ 1 )"),
        ("o1", "1re", ""),
        ("o", "a1i", "o1", f"|- ( {P4} -> 1 e. RR )"),
        ("c2", "jca", "o x1"),
        ("qi", "nmoile", "n v l m",
         f"|- ( ( ( {FN} /\\ X e. V ) /\\ ( 1 e. RR /\\ ( L ` X ) <_ 1 ) ) "
         f"-> {MFX} <_ ( ( N ` F ) x. 1 ) )"),
        ("q", "syl2anc", "fx c2 qi"),
    ] + via("nf", "nghmcl", "n", f"|- ( {FN} -> ( N ` F ) e. RR )", "f",
            "syl")
    + [
        ("nc", "recnd", "nf"),
        ("e", "mulridd", "nc"),
        ("qed", "breqtrd", "q e"),
    ],
)

# nmolbb: opNorm_le_iff.
ALLX = "A. x e. V ( M ` ( F ` x ) ) <_ ( A x. ( L ` x ) )"
P5 = f"( {NG3} /\\ A e. RR /\\ 0 <_ A )"
Q5 = f"( {P5} /\\ ( N ` F ) <_ A )"
R5 = f"( {Q5} /\\ x e. V )"
nmolbb = dict(
    label="nmolbb", lean=CLM + "opNorm__le__iff", module=OB,
    text="The operator norm of a group homomorphism is at most a nonnegative "
    "real number exactly when that number bounds the ratio of norms "
    "everywhere.  Compare ~ nmolb and ~ nmoleub .",
    hyps=[HN, HV, HL, HM],
    dvlines=dvs(("x",), ("A", "F", "L", "M", "N", "S", "T", "V")),
    concl=f"|- ( {P5} -> ( ( N ` F ) <_ A <-> {ALLX} ) )",
    steps=[
        ("bi", "nmolb", "n v l m",
         f"|- ( {P5} -> ( {ALLX} -> ( N ` F ) <_ A ) )"),
        ("g3", "simpl1", "", f"|- ( {Q5} -> {NG3} )"),
        ("g3s", "simp1d", "g3"),
        ("g3t", "simp2d", "g3"),
        ("g3g", "simp3d", "g3"),
        ("a", "simpl2", "", f"|- ( {Q5} -> A e. RR )"),
        ("le", "simpr", "", f"|- ( {Q5} -> ( N ` F ) <_ A )"),
        ("bd", "bddnghm", "n",
         f"|- ( ( {NG3} /\\ ( A e. RR /\\ ( N ` F ) <_ A ) ) -> {FN} )"),
        ("fq", "syl32anc", "g3s g3t g3g a le bd"),
        ("fr", "adantr", "fq", f"|- ( {R5} -> {FN} )"),
        ("xr", "simpr", "", f"|- ( {R5} -> x e. V )"),
        ("ar", "adantr", "a", f"|- ( {R5} -> A e. RR )"),
        ("lr", "adantr", "le", f"|- ( {R5} -> ( N ` F ) <_ A )"),
        ("c1", "jca", "fr xr"),
        ("c2", "jca", "ar lr"),
        ("ui", "nmoile2", "n v l m",
         f"|- ( ( ( {FN} /\\ x e. V ) /\\ ( A e. RR /\\ ( N ` F ) <_ A ) ) "
         "-> ( M ` ( F ` x ) ) <_ ( A x. ( L ` x ) ) )"),
        ("u", "syl2anc", "c1 c2 ui"),
        ("ra", "ralrimiva", "u"),
        ("fw", "ex", "ra"),
        ("qed", "impbid", "fw bi"),
    ],
)

# nmoeq: opNorm_eq_of_bounds.
ALLR = ("A. r e. ( 0 [,) +oo ) ( A. x e. V "
        "( M ` ( F ` x ) ) <_ ( r x. ( L ` x ) ) -> A <_ r )")
nmoeq = dict(
    label="nmoeq", lean=CLM + "opNorm__eq__of__bounds", module=OB,
    text="A nonnegative bound on the ratio of norms which is below every "
    "other such bound is the operator norm.  Compare ~ nmolb and "
    "~ nmogelb .",
    hyps=[HN, HV, HL, HM,
          ("1", "|- ( ph -> S e. NrmGrp )"),
          ("2", "|- ( ph -> T e. NrmGrp )"),
          ("3", "|- ( ph -> F e. ( S GrpHom T ) )"),
          ("4", "|- ( ph -> A e. RR )"),
          ("5", "|- ( ph -> 0 <_ A )"),
          ("6", "|- ( ph -> A. x e. V\n      "
           "( M ` ( F ` x ) ) <_ ( A x. ( L ` x ) ) )"),
          ("7", "|- ( ph -> A. r e. ( 0 [,) +oo ) ( A. x e. V\n      "
           "( M ` ( F ` x ) ) <_ ( r x. ( L ` x ) ) -> A <_ r ) )")],
    dvlines=dvs(("r", "x"), ("A", "F", "L", "M", "N", "S", "T", "V")),
    concl="|- ( ph -> ( N ` F ) = A )",
    steps=[
        ("li", "nmolb", "n v l m",
         f"|- ( {P5} -> ( {ALLX} -> ( N ` F ) <_ A ) )"),
        ("lb", "syl311anc", "1 2 3 4 5 li"),
        ("le", "mpd", "6 lb"),
        ("ax", "rexrd", "4"),
        ("gi", "nmogelb", "n v l m",
         f"|- ( ( {NG3} /\\ A e. RR* ) -> ( A <_ ( N ` F ) <-> {ALLR} ) )"),
        ("gb", "syl31anc", "1 2 3 ax gi"),
        ("ge", "mpbird", "7 gb"),
        ("nci", "nmocl", "n", f"|- ( {NG3} -> ( N ` F ) e. RR* )"),
        ("nc", "syl3anc", "1 2 3 nci"),
        ("qed", "xrletrid", "nc ax le ge"),
    ],
)

# nmoidle: norm_id_le.
NS = "( norm ` S )"
RI = "( S e. NrmGrp /\\ x e. V )"
IV = "( _I |` V )"
nmoidle = dict(
    label="nmoidle", lean=CLM + "norm__id__le", module=OB,
    text="The operator norm of the identity of a normed group is at most "
    "one.  Compare ~ nmoid , which needs a nontrivial group.",
    hyps=[("n", "|- N = ( S normOp S )"), HV],
    dvlines=dvs(("x",), ("N", "S", "V")),
    concl=f"|- ( S e. NrmGrp -> ( N ` {IV} ) <_ 1 )",
    steps=[
        ("s", "id", "", "|- ( S e. NrmGrp -> S e. NrmGrp )"),
    ] + via("gr", "ngpgrp", "", "|- ( S e. NrmGrp -> S e. Grp )", "s", "syl")
    + via("h", "idghm", "v", f"|- ( S e. Grp -> {IV} e. ( S GrpHom S ) )",
          "gr", "syl")
    + [
        ("x", "simpr", "", f"|- ( {RI} -> x e. V )"),
        ("fi", "fvresi", "", f"|- ( x e. V -> ( {IV} ` x ) = x )"),
        ("fv", "syl", "x fi"),
        ("e1", "fveq2d", "fv",
         f"|- ( {RI} -> ( {NS} ` ( {IV} ` x ) ) = ( {NS} ` x ) )"),
    ] + eqids("esn") + [
        ("c", "nmcl", "v esn", f"|- ( {RI} -> ( {NS} ` x ) e. RR )"),
        ("cc", "recnd", "c"),
        ("e2", "mullidd", "cc"),
        ("e3", "eqtr4d", "e1 e2"),
        ("c2", "eqeltrd", "e1 c"),
        ("u", "eqled", "c2 e3"),
        ("ra", "ralrimiva", "u"),
        ("o1", "1re", ""),
        ("o", "a1i", "o1", "|- ( S e. NrmGrp -> 1 e. RR )"),
        ("z1", "0le1", ""),
        ("z", "a1i", "z1", "|- ( S e. NrmGrp -> 0 <_ 1 )"),
        ("bi", "nmolb", "n v esn esn",
         f"|- ( ( ( S e. NrmGrp /\\ S e. NrmGrp /\\ {IV} e. ( S GrpHom S ) ) "
         f"/\\ 1 e. RR /\\ 0 <_ 1 ) -> ( A. x e. V ( {NS} ` ( {IV} ` x ) ) "
         f"<_ ( 1 x. ( {NS} ` x ) ) -> ( N ` {IV} ) <_ 1 ) )"),
        ("b", "syl311anc", "s s h o z bi"),
        ("qed", "mpd", "ra b"),
    ],
)

# nmoisle1: LinearIsometry.norm_toContinuousLinearMap_le.
ALLE = "A. x e. V ( M ` ( F ` x ) ) = ( L ` x )"
P6 = f"( {NG3} /\\ {ALLE} )"
RG = f"( {NG3} /\\ x e. V )"
LX = "( L ` x )"
nmoisle1 = dict(
    label="nmoisle1",
    lean="LinearIsometry.norm__toContinuousLinearMap__le", module=OB,
    text="A group homomorphism between normed groups which preserves the "
    "norm has operator norm at most one.",
    hyps=[HN, HV, HL, HM],
    dvlines=dvs(("x",), ("F", "L", "M", "N", "S", "T", "V")),
    concl=f"|- ( {P6} -> ( N ` F ) <_ 1 )",
    steps=[
        ("s", "simp1", "", f"|- ( {NG3} -> S e. NrmGrp )"),
        ("t", "simp2", "", f"|- ( {NG3} -> T e. NrmGrp )"),
        ("g", "simp3", "", f"|- ( {NG3} -> F e. ( S GrpHom T ) )"),
        ("sr", "adantr", "s", f"|- ( {RG} -> S e. NrmGrp )"),
        ("x", "simpr", "", f"|- ( {RG} -> x e. V )"),
    ] + via("c", "nmcl", "v l",
            f"|- ( ( S e. NrmGrp /\\ x e. V ) -> {LX} e. RR )", "sr x",
            "syl2anc")
    + [
        ("cc", "recnd", "c"),
        ("e2", "mullidd", "cc"),
        ("e3", "eqcomd", "e2"),
        ("le", "eqled", "c e3"),
        ("bq", "breq1", "",
         f"|- ( ( M ` ( F ` x ) ) = {LX} -> ( ( M ` ( F ` x ) ) <_ "
         f"( 1 x. {LX} ) <-> {LX} <_ ( 1 x. {LX} ) ) )"),
        ("bc", "biimprcd", "bq"),
        ("u", "syl", "le bc"),
        ("ri", "ralimdva", "u"),
        ("o1", "1re", ""),
        ("o", "a1i", "o1", f"|- ( {NG3} -> 1 e. RR )"),
        ("z1", "0le1", ""),
        ("z", "a1i", "z1", f"|- ( {NG3} -> 0 <_ 1 )"),
        ("bi", "nmolb", "n v l m",
         f"|- ( ( {NG3} /\\ 1 e. RR /\\ 0 <_ 1 ) -> "
         "( A. x e. V ( M ` ( F ` x ) ) <_ ( 1 x. ( L ` x ) ) -> "
         "( N ` F ) <_ 1 ) )"),
        ("b", "syl311anc", "s t g o z bi"),
        ("cb", "syld", "ri b"),
        ("qed", "imp", "cb"),
    ],
)

# nmosubgle1: Submodule.norm_subtypeL_le.
P7 = "( G e. NrmGrp /\\ A e. ( SubGrp ` G ) )"
R7 = f"( {P7} /\\ x e. ( Base ` H ) )"
IA = "( _I |` A )"
BH = "( Base ` H )"
nmosubgle1 = dict(
    label="nmosubgle1", lean="Submodule.norm__subtypeL__le", module=OB,
    text="The inclusion of a subgroup of a normed group has operator norm at "
    "most one.  Compare ~ nmoidle .",
    hyps=[("h", "|- H = ( G |`s A )"), ("n", "|- N = ( H normOp G )")],
    dvlines=dvs(("x",), ("A", "G", "H", "N")),
    concl=f"|- ( {P7} -> ( N ` {IA} ) <_ 1 )",
    steps=[
        ("g", "simpl", "", f"|- ( {P7} -> G e. NrmGrp )"),
        ("a", "simpr", "", f"|- ( {P7} -> A e. ( SubGrp ` G ) )"),
        ("hn", "subgngp", "h", f"|- ( {P7} -> H e. NrmGrp )"),
    ] + via("b", "subgbas", "h",
            f"|- ( A e. ( SubGrp ` G ) -> A = {BH} )", "a", "syl")
    + via("hgr", "ngpgrp", "", "|- ( H e. NrmGrp -> H e. Grp )", "hn", "syl")
    + [("eb", "eqid", "", f"|- {BH} = {BH}")]
    + via("i1", "idghm", "eb",
          f"|- ( H e. Grp -> ( _I |` {BH} ) e. ( H GrpHom H ) )", "hgr",
          "syl")
    + [
        ("rq", "reseq2d", "b", f"|- ( {P7} -> {IA} = ( _I |` {BH} ) )"),
        ("i2", "eqeltrd", "rq i1"),
    ] + via("i3", "resghm2", "h",
            f"|- ( ( {IA} e. ( H GrpHom H ) /\\ A e. ( SubGrp ` G ) ) -> "
            f"{IA} e. ( H GrpHom G ) )", "i2 a", "syl2anc")
    + [
        ("xr", "simpr", "", f"|- ( {R7} -> x e. {BH} )"),
        ("br", "adantr", "b", f"|- ( {R7} -> A = {BH} )"),
        ("xa", "eleqtrrd", "xr br"),
        ("fi", "fvresi", "", f"|- ( x e. A -> ( {IA} ` x ) = x )"),
        ("fv", "syl", "xa fi"),
        ("e1", "fveq2d", "fv",
         f"|- ( {R7} -> ( ( norm ` G ) ` ( {IA} ` x ) ) = "
         "( ( norm ` G ) ` x ) )"),
        ("ar", "adantr", "a", f"|- ( {R7} -> A e. ( SubGrp ` G ) )"),
        ("eng", "eqid", "", "|- ( norm ` G ) = ( norm ` G )"),
        ("enh", "eqid", "", "|- ( norm ` H ) = ( norm ` H )"),
    ] + via("s2", "subgnm2", "h eng enh",
            "|- ( ( A e. ( SubGrp ` G ) /\\ x e. A ) -> "
            "( ( norm ` H ) ` x ) = ( ( norm ` G ) ` x ) )", "ar xa",
            "syl2anc")
    + [
        ("e2", "eqtr4d", "e1 s2"),
        ("ra", "ralrimiva", "e2"),
        ("qi", "nmoisle1", "n eb enh eng",
         f"|- ( ( ( H e. NrmGrp /\\ G e. NrmGrp /\\ {IA} e. ( H GrpHom G ) ) "
         f"/\\ A. x e. {BH} ( ( norm ` G ) ` ( {IA} ` x ) ) = "
         f"( ( norm ` H ) ` x ) ) -> ( N ` {IA} ) <_ 1 )"),
        ("qed", "syl31anc", "hn g i3 ra qi"),
    ],
)

# Negation.
IF = "( I o. F )"
P8 = f"( T e. Abel /\\ {FN} )"
R8 = f"( {P8} /\\ x e. ( Base ` S ) )"
MT, LS = "( norm ` T )", "( norm ` S )"


def negsteps(nn, nref):
    """Returns steps proving that ( I o. F ) has norm at most that of F."""
    nf = f"( {nn} ` F )"
    return ([
        ("ab", "simpl", "", f"|- ( {P8} -> T e. Abel )"),
        ("f", "simpr", "", f"|- ( {P8} -> {FN} )"),
    ] + rcl() + eqids("tb", "sb", "esn", "emt") + via(
        "ig", "invghm", "tb i", f"|- ( T e. Abel <-> I e. ( T GrpHom T ) )",
        "", "biimpi") + [
        ("igs", "syl", "ab ig"),
    ] + via("hg", "ghmco", "",
            f"|- ( ( I e. ( T GrpHom T ) /\\ F e. ( S GrpHom T ) ) -> "
            f"{IF} e. ( S GrpHom T ) )", "igs g", "syl2anc")
    + via("nf", "nghmcl", nref, f"|- ( {FN} -> {nf} e. RR )", "f", "syl")
    + via("n0", "nmoge0", nref, f"|- ( {NG3} -> 0 <_ {nf} )", "s t g",
          "syl3anc")
    + [
        ("xr", "simpr", "", f"|- ( {R8} -> x e. ( Base ` S ) )"),
    ] + via("ff", "ghmf", "sb tb",
            "|- ( F e. ( S GrpHom T ) -> F : ( Base ` S ) --> ( Base ` T ) )",
            "g", "syl")
    + [
        ("ffr", "adantr", "ff",
         f"|- ( {R8} -> F : ( Base ` S ) --> ( Base ` T ) )"),
    ] + via("cv", "fvco3", "",
            "|- ( ( F : ( Base ` S ) --> ( Base ` T ) /\\ x e. ( Base ` S ) )"
            f" -> ( {IF} ` x ) = ( I ` ( F ` x ) ) )", "ffr xr", "syl2anc")
    + [
        ("e1", "fveq2d", "cv",
         f"|- ( {R8} -> ( {MT} ` ( {IF} ` x ) ) = "
         f"( {MT} ` ( I ` ( F ` x ) ) ) )"),
        ("tr", "adantr", "t", f"|- ( {R8} -> T e. NrmGrp )"),
        ("fxw", "ffvelcdmd", "ffr xr"),
    ] + via("nv", "nminv", "tb emt i",
            "|- ( ( T e. NrmGrp /\\ ( F ` x ) e. ( Base ` T ) ) -> "
            f"( {MT} ` ( I ` ( F ` x ) ) ) = ( {MT} ` ( F ` x ) ) )",
            "tr fxw", "syl2anc")
    + [
        ("e2", "eqtrd", "e1 nv"),
        ("fr", "adantr", "f", f"|- ( {R8} -> {FN} )"),
    ] + via("o", "nmoi", f"{nref} sb esn emt",
            f"|- ( ( {FN} /\\ x e. ( Base ` S ) ) -> ( {MT} ` ( F ` x ) ) "
            f"<_ ( {nf} x. ( {LS} ` x ) ) )", "fr xr", "syl2anc")
    + [
        ("u", "eqbrtrd", "e2 o"),
        ("ra", "ralrimiva", "u"),
    ] + via("b", "nmolb", f"{nref} sb esn emt",
            f"|- ( ( ( S e. NrmGrp /\\ T e. NrmGrp /\\ {IF} e. "
            f"( S GrpHom T ) ) /\\ {nf} e. RR /\\ 0 <_ {nf} ) -> "
            f"( A. x e. ( Base ` S ) ( {MT} ` ( {IF} ` x ) ) <_ "
            f"( {nf} x. ( {LS} ` x ) ) -> ( {nn} ` {IF} ) <_ {nf} ) )",
            "s t hg nf n0", "syl311anc") + [
        ("le", "mpd", "ra b"),
    ])


NO = "( S normOp T )"
HI = ("i", "|- I = ( invg ` T )")
DVN = dvs(("x",), ("F", "I", "N", "S", "T"))
nghmneg = dict(
    label="nghmneg", lean=None, module=OB,
    text="The negation of a bounded group homomorphism into an abelian "
    "normed group is bounded.  Compare ~ nghmplusg and "
    "ContinuousLinearMap.opNorm__neg in Lean's Mathlib.",
    hyps=[HI],
    dvlines=dvs(("x",), ("F", "I", "S", "T")),
    concl=f"|- ( {P8} -> {IF} e. ( S NGHom T ) )",
    steps=[("en", "eqid", "", f"|- {NO} = {NO}")] + negsteps(NO, "en") + [
        ("bdi", "bddnghm", "en",
         f"|- ( ( ( S e. NrmGrp /\\ T e. NrmGrp /\\ {IF} e. ( S GrpHom T ) )"
         f" /\\ ( ( {NO} ` F ) e. RR /\\ ( {NO} ` {IF} ) <_ ( {NO} ` F ) ) )"
         f" -> {IF} e. ( S NGHom T ) )"),
        ("qed", "syl32anc", "s t hg nf le bdi"),
    ],
)

nmoneg = dict(
    label="nmoneg", lean=CLM + "opNorm__neg", module=OB,
    text="The operator norm of the negation of a bounded group homomorphism "
    "into an abelian normed group equals the operator norm of the "
    "homomorphism.",
    hyps=[HN, HI],
    dvlines=DVN,
    concl=f"|- ( {P8} -> ( N ` {IF} ) = ( N ` F ) )",
    steps=negsteps("N", "n") + [
        ("ng", "nghmneg", "i", f"|- ( {P8} -> {IF} e. ( S NGHom T ) )"),
    ] + via("mc", "nghmcl", "n",
            f"|- ( {IF} e. ( S NGHom T ) -> ( N ` {IF} ) e. RR )", "ng",
            "syl")
    + via("m0", "nmoge0", "n",
          f"|- ( ( S e. NrmGrp /\\ T e. NrmGrp /\\ {IF} e. ( S GrpHom T ) ) "
          f"-> 0 <_ ( N ` {IF} ) )", "s t hg", "syl3anc")
    + [
        ("ngr", "adantr", "ng", f"|- ( {R8} -> {IF} e. ( S NGHom T ) )"),
    ] + via("p", "nmoi", "n sb esn emt",
            f"|- ( ( {IF} e. ( S NGHom T ) /\\ x e. ( Base ` S ) ) -> "
            f"( {MT} ` ( {IF} ` x ) ) <_ ( ( N ` {IF} ) x. "
            f"( {LS} ` x ) ) )", "ngr xr", "syl2anc")
    + [
        ("u2", "eqbrtrrd", "e2 p"),
        ("ra2", "ralrimiva", "u2"),
    ] + via("b2", "nmolb", "n sb esn emt",
            f"|- ( ( {NG3} /\\ ( N ` {IF} ) e. RR /\\ 0 <_ ( N ` {IF} ) ) "
            f"-> ( A. x e. ( Base ` S ) ( {MT} ` ( F ` x ) ) <_ "
            f"( ( N ` {IF} ) x. ( {LS} ` x ) ) -> "
            f"( N ` F ) <_ ( N ` {IF} ) ) )", "s t g mc m0", "syl311anc")
    + [
        ("ge", "mpd", "ra2 b2"),
        ("lt", "letri3d", "mc nf"),
        ("qed", "mpbir2and", "le ge lt"),
    ],
)

# Scalar multiples.
GV = "( ( V X. { A } ) oF .x. F )"
P9 = "( J e. CRing /\\ A e. K /\\ F e. ( S NMHom T ) )"
R9 = f"( {P9} /\\ x e. V )"
HS = ("s", "|- .x. = ( .s ` T )")
HJ = ("j", "|- J = ( Scalar ` T )")
HK = ("k", "|- K = ( Base ` J )")


def vscsteps(nn, nref, ee, eref):
    """Returns steps bounding the operator norm of a scalar multiple."""
    nf = f"( {nn} ` F )"
    ea = f"( {ee} ` A )"
    bd = f"( {ea} x. {nf} )"
    return ([
        ("c", "simp1", "", f"|- ( {P9} -> J e. CRing )"),
        ("a", "simp2", "", f"|- ( {P9} -> A e. K )"),
        ("f", "simp3", "", f"|- ( {P9} -> F e. ( S NMHom T ) )"),
    ] + eqids("tb", "esn", "emt") + via(
        "fl", "nmhmlmhm", "", "|- ( F e. ( S NMHom T ) -> F e. ( S LMHom T ) )",
        "f", "syl") + via(
        "fn", "nmhmnghm", "", f"|- ( F e. ( S NMHom T ) -> {FN} )", "f",
        "syl") + via(
        "sm", "nmhmrcl1", "", "|- ( F e. ( S NMHom T ) -> S e. NrmMod )", "f",
        "syl") + via(
        "tm", "nmhmrcl2", "", "|- ( F e. ( S NMHom T ) -> T e. NrmMod )", "f",
        "syl") + via(
        "sg", "nlmngp", "", "|- ( S e. NrmMod -> S e. NrmGrp )", "sm", "syl")
    + via("tg", "nlmngp", "", "|- ( T e. NrmMod -> T e. NrmGrp )", "tm", "syl")
    + via("gf", "nmhmghm", "",
          "|- ( F e. ( S NMHom T ) -> F e. ( S GrpHom T ) )", "f", "syl")
    + via("gl", "lmhmvsca", "v s j k",
          f"|- ( ( J e. CRing /\\ A e. K /\\ F e. ( S LMHom T ) ) -> "
          f"{GV} e. ( S LMHom T ) )", "c a fl", "syl3anc")
    + via("gg", "lmghm", "",
          f"|- ( {GV} e. ( S LMHom T ) -> {GV} e. ( S GrpHom T ) )", "gl",
          "syl")
    + [
        ("vx", "fvexi", "v"),
        ("ve", "a1i", "vx", f"|- ( {P9} -> V e. _V )"),
    ] + via("ff", "ghmf", "v tb",
            "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )", "gf",
            "syl")
    + via("fnv", "ffn", "", "|- ( F : V --> ( Base ` T ) -> F Fn V )", "ff",
          "syl")
    + [
        ("fe", "eqidd", "", f"|- ( {R9} -> ( F ` x ) = ( F ` x ) )"),
        ("ov", "ofc1", "ve a fnv fe",
         f"|- ( {R9} -> ( {GV} ` x ) = ( A .x. ( F ` x ) ) )"),
        ("e1", "fveq2d", "ov",
         f"|- ( {R9} -> ( {MT} ` ( {GV} ` x ) ) = "
         f"( {MT} ` ( A .x. ( F ` x ) ) ) )"),
        ("tmr", "adantr", "tm", f"|- ( {R9} -> T e. NrmMod )"),
        ("ar", "adantr", "a", f"|- ( {R9} -> A e. K )"),
        ("xr", "simpr", "", f"|- ( {R9} -> x e. V )"),
        ("ffr", "adantr", "ff", f"|- ( {R9} -> F : V --> ( Base ` T ) )"),
        ("fxw", "ffvelcdmd", "ffr xr"),
    ] + via("nv", "nmvs", f"tb emt s j k {eref}",
            "|- ( ( T e. NrmMod /\\ A e. K /\\ ( F ` x ) e. ( Base ` T ) ) "
            f"-> ( {MT} ` ( A .x. ( F ` x ) ) ) = "
            f"( {ea} x. ( {MT} ` ( F ` x ) ) ) )", "tmr ar fxw", "syl3anc")
    + [
        ("e2", "eqtrd", "e1 nv"),
        ("fnr", "adantr", "fn", f"|- ( {R9} -> {FN} )"),
    ] + via("o", "nmoi", f"{nref} v esn emt",
            f"|- ( ( {FN} /\\ x e. V ) -> ( {MT} ` ( F ` x ) ) <_ "
            f"( {nf} x. ( {LS} ` x ) ) )", "fnr xr", "syl2anc")
    + via("jr", "nlmnrg", "j", "|- ( T e. NrmMod -> J e. NrmRing )", "tm",
          "syl")
    + via("jg", "nrgngp", "", "|- ( J e. NrmRing -> J e. NrmGrp )", "jr",
          "syl")
    + via("ea", "nmcl", f"k {eref}",
          f"|- ( ( J e. NrmGrp /\\ A e. K ) -> {ea} e. RR )", "jg a",
          "syl2anc")
    + via("e0", "nmge0", f"k {eref}",
          f"|- ( ( J e. NrmGrp /\\ A e. K ) -> 0 <_ {ea} )", "jg a",
          "syl2anc")
    + via("nf", "nghmcl", nref, f"|- ( {FN} -> {nf} e. RR )", "fn", "syl")
    + via("n0", "nmoge0", nref, f"|- ( {NG3} -> 0 <_ {nf} )", "sg tg gf",
          "syl3anc")
    + [
        ("ear", "adantr", "ea", f"|- ( {R9} -> {ea} e. RR )"),
        ("e0r", "adantr", "e0", f"|- ( {R9} -> 0 <_ {ea} )"),
        ("nfr", "adantr", "nf", f"|- ( {R9} -> {nf} e. RR )"),
        ("tgr", "adantr", "tg", f"|- ( {R9} -> T e. NrmGrp )"),
        ("sgr", "adantr", "sg", f"|- ( {R9} -> S e. NrmGrp )"),
    ] + via("mf", "nmcl", "tb emt",
            "|- ( ( T e. NrmGrp /\\ ( F ` x ) e. ( Base ` T ) ) -> "
            f"( {MT} ` ( F ` x ) ) e. RR )", "tgr fxw", "syl2anc")
    + via("lx", "nmcl", "v esn",
          f"|- ( ( S e. NrmGrp /\\ x e. V ) -> ( {LS} ` x ) e. RR )",
          "sgr xr", "syl2anc")
    + [
        ("r1", "remulcld", "nfr lx"),
        ("m2", "lemul2ad", "mf r1 ear e0r o"),
        ("u1", "eqbrtrd", "e2 m2"),
        ("eac", "recnd", "ear"),
        ("nfc", "recnd", "nfr"),
        ("lxc", "recnd", "lx"),
        ("as", "mulassd", "eac nfc lxc"),
        ("u", "breqtrrd", "u1 as"),
        ("ra", "ralrimiva", "u"),
        ("bb", "remulcld", "ea nf"),
        ("b0", "mulge0d", "ea nf e0 n0"),
    ] + via("b", "nmolb", f"{nref} v esn emt",
            f"|- ( ( ( S e. NrmGrp /\\ T e. NrmGrp /\\ {GV} e. "
            f"( S GrpHom T ) ) /\\ {bd} e. RR /\\ 0 <_ {bd} ) -> "
            f"( A. x e. V ( {MT} ` ( {GV} ` x ) ) <_ ( {bd} x. "
            f"( {LS} ` x ) ) -> ( {nn} ` {GV} ) <_ {bd} ) )",
            "sg tg gg bb b0", "syl311anc") + [
        ("le", "mpd", "ra b"),
    ])


nmovsle = dict(
    label="nmovsle", lean=CLM + "opNorm__smul__le", module=OB,
    text="The operator norm of a scalar multiple of a bounded linear map "
    "into a normed module over a commutative ring is at most the norm of "
    "the scalar times the operator norm.  Compare ~ nmvs and ~ lmhmvsca .",
    hyps=[HN, HV, HS, HJ, HK, ("e", "|- E = ( norm ` J )")],
    dvlines=dvs(("x",), ("A", "E", "F", "J", "K", "N", "S", "T", "V",
                         ".x.")),
    concl=f"|- ( {P9} -> ( N ` {GV} ) <_ ( ( E ` A ) x. ( N ` F ) ) )",
    steps=vscsteps("N", "n", "E", "e"),
)

EJ = "( norm ` J )"
nmhmvsca = dict(
    label="nmhmvsca", lean=None, module=OB,
    text="A scalar multiple of a bounded linear map into a normed module "
    "over a commutative ring is a bounded linear map.  Compare "
    "~ lmhmvsca , ~ nmhmplusg and ContinuousLinearMap.opNorm__smul__le in "
    "Lean's Mathlib.",
    hyps=[HV, HS, HJ, HK],
    dvlines=dvs(("x",), ("A", "F", "J", "K", "S", "T", "V", ".x.")),
    concl=f"|- ( {P9} -> {GV} e. ( S NMHom T ) )",
    steps=[
        ("en", "eqid", "", f"|- {NO} = {NO}"),
        ("ee", "eqid", "", f"|- {EJ} = {EJ}"),
    ] + vscsteps(NO, "en", EJ, "ee") + [
        ("bdi", "bddnghm", "en",
         f"|- ( ( ( S e. NrmGrp /\\ T e. NrmGrp /\\ {GV} e. ( S GrpHom T ) )"
         f" /\\ ( ( ( {EJ} ` A ) x. ( {NO} ` F ) ) e. RR /\\ ( {NO} ` {GV} )"
         f" <_ ( ( {EJ} ` A ) x. ( {NO} ` F ) ) ) ) -> "
         f"{GV} e. ( S NGHom T ) )"),
        ("gn", "syl32anc", "sg tg gg bb le bdi"),
    ] + via("gc", "nghmcl", "en",
            f"|- ( {GV} e. ( S NGHom T ) -> ( {NO} ` {GV} ) e. RR )", "gn",
            "syl")
    + via("is", "isnmhm2", "en",
          f"|- ( ( S e. NrmMod /\\ T e. NrmMod /\\ {GV} e. ( S LMHom T ) ) "
          f"-> ( {GV} e. ( S NMHom T ) <-> ( {NO} ` {GV} ) e. RR ) )",
          "sm tm gl", "syl3anc")
    + [("qed", "mpbird", "gc is")],
)

# Lipschitz bounds.
HC = ("c", "|- C = ( dist ` S )")
HD = ("d", "|- D = ( dist ` T )")
Z = "( 0g ` S )"
ALL2 = ("A. x e. V A. y e. V ( ( F ` x ) D ( F ` y ) ) <_ "
        "( A x. ( x C y ) )")
PA = f"( {NG3} /\\ ( A e. RR /\\ 0 <_ A ) )"
P10 = f"( {NG3} /\\ ( A e. RR /\\ 0 <_ A ) /\\ {ALL2} )"
RA = f"( {PA} /\\ x e. V )"
ALLY = "A. y e. V ( ( F ` x ) D ( F ` y ) ) <_ ( A x. ( x C y ) )"
FZ = f"( ( F ` x ) D ( F ` {Z} ) ) <_ ( A x. ( x C {Z} ) )"
nmolip = dict(
    label="nmolip", lean=CLM + "opNorm__le__of__lipschitzWith", module=OB,
    text="A group homomorphism between normed groups which is Lipschitz "
    "with a nonnegative constant has operator norm at most that constant.  "
    "Compare ~ nmods .",
    hyps=[HN, HV, HC, HD],
    dvlines=dvs(("x", "y"), ("A", "C", "D", "F", "N", "S", "T", "V")),
    concl=f"|- ( {P10} -> ( N ` F ) <_ A )",
    steps=[
        ("g3", "simpl", "", f"|- ( {PA} -> {NG3} )"),
        ("s", "simp1d", "g3"),
        ("t", "simp2d", "g3"),
        ("g", "simp3d", "g3"),
        ("aa", "simpr", "", f"|- ( {PA} -> ( A e. RR /\\ 0 <_ A ) )"),
        ("a", "simpld", "aa"),
        ("a0", "simprd", "aa"),
    ] + eqids("sz", "tz", "tb", "esn", "emt")
    + via("sgr", "ngpgrp", "", "|- ( S e. NrmGrp -> S e. Grp )", "s", "syl")
    + via("z", "grpidcl", "v sz", f"|- ( S e. Grp -> {Z} e. V )", "sgr",
          "syl")
    + [
        ("zr", "adantr", "z", f"|- ( {RA} -> {Z} e. V )"),
        ("yid", "id", "", f"|- ( y = {Z} -> y = {Z} )"),
        ("y1", "fveq2d", "yid", f"|- ( y = {Z} -> ( F ` y ) = ( F ` {Z} ) )"),
        ("y2", "oveq2d", "y1",
         f"|- ( y = {Z} -> ( ( F ` x ) D ( F ` y ) ) = "
         f"( ( F ` x ) D ( F ` {Z} ) ) )"),
        ("y3", "oveq2d", "yid", f"|- ( y = {Z} -> ( x C y ) = ( x C {Z} ) )"),
        ("y4", "oveq2d", "y3",
         f"|- ( y = {Z} -> ( A x. ( x C y ) ) = ( A x. ( x C {Z} ) ) )"),
        ("y5", "breq12d", "y2 y4",
         f"|- ( y = {Z} -> ( ( ( F ` x ) D ( F ` y ) ) <_ "
         f"( A x. ( x C y ) ) <-> {FZ} ) )"),
    ] + via("sp", "rspcv", "y5", f"|- ( {Z} e. V -> ( {ALLY} -> {FZ} ) )",
            "zr", "syl")
    + via("id0", "ghmid", "sz tz",
          f"|- ( F e. ( S GrpHom T ) -> ( F ` {Z} ) = ( 0g ` T ) )", "g",
          "syl")
    + via("ff", "ghmf", "v tb",
          "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )", "g", "syl")
    + [
        ("ffr", "adantr", "ff", f"|- ( {RA} -> F : V --> ( Base ` T ) )"),
        ("xr", "simpr", "", f"|- ( {RA} -> x e. V )"),
        ("fxw", "ffvelcdmd", "ffr xr"),
        ("id0r", "adantr", "id0",
         f"|- ( {RA} -> ( F ` {Z} ) = ( 0g ` T ) )"),
    ] + via("mv", "nmval", "emt tb tz d",
            f"|- ( ( F ` x ) e. ( Base ` T ) -> ( {MT} ` ( F ` x ) ) = "
            "( ( F ` x ) D ( 0g ` T ) ) )", "fxw", "syl")
    + [
        ("w1", "oveq2d", "id0r",
         f"|- ( {RA} -> ( ( F ` x ) D ( F ` {Z} ) ) = "
         "( ( F ` x ) D ( 0g ` T ) ) )"),
        ("w2", "eqtr4d", "mv w1"),
    ] + via("lv", "nmval", "esn v sz c",
            f"|- ( x e. V -> ( {LS} ` x ) = ( x C {Z} ) )", "xr", "syl")
    + [
        ("w3", "oveq2d", "lv",
         f"|- ( {RA} -> ( A x. ( {LS} ` x ) ) = ( A x. ( x C {Z} ) ) )"),
        ("bq", "breq12d", "w2 w3",
         f"|- ( {RA} -> ( ( {MT} ` ( F ` x ) ) <_ ( A x. ( {LS} ` x ) ) "
         f"<-> {FZ} ) )"),
        ("u", "sylibrd", "sp bq"),
        ("ri", "ralimdva", "u"),
    ] + via("b", "nmolb", "n v esn emt",
            f"|- ( ( {NG3} /\\ A e. RR /\\ 0 <_ A ) -> "
            f"( A. x e. V ( {MT} ` ( F ` x ) ) <_ ( A x. ( {LS} ` x ) ) -> "
            "( N ` F ) <_ A ) )", "s t g a a0", "syl311anc")
    + [
        ("c", "syld", "ri b"),
        ("qed", "3impia", "c"),
    ],
)

P11 = (f"( {FN} /\\ ( A e. V /\\ B e. V ) /\\ "
       "( R e. RR /\\ ( N ` F ) <_ R ) )")
FAB = "( ( F ` A ) D ( F ` B ) )"
nmodsle = dict(
    label="nmodsle", lean=CLM + "lipschitzWith__of__opNorm__le", module=OB,
    text="A bounded group homomorphism is Lipschitz with any bound on its "
    "operator norm as constant.  Compare ~ nmods .",
    hyps=[HN, HV, HC, HD],
    concl=f"|- ( {P11} -> {FAB} <_ ( R x. ( A C B ) ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {P11} -> {FN} )"),
        ("ab", "simp2", "", f"|- ( {P11} -> ( A e. V /\\ B e. V ) )"),
        ("a", "simpld", "ab"),
        ("b", "simprd", "ab"),
        ("rr", "simp3", "",
         f"|- ( {P11} -> ( R e. RR /\\ ( N ` F ) <_ R ) )"),
        ("r", "simpld", "rr"),
        ("le", "simprd", "rr"),
    ] + via("i", "nmods", "n v c d",
            f"|- ( ( {FN} /\\ A e. V /\\ B e. V ) -> {FAB} <_ "
            "( ( N ` F ) x. ( A C B ) ) )", "f a b", "syl3anc")
    + rcl() + eqids("tb")
    + via("nf", "nghmcl", "n", f"|- ( {FN} -> ( N ` F ) e. RR )", "f", "syl")
    + via("sm", "ngpms", "", "|- ( S e. NrmGrp -> S e. MetSp )", "s", "syl")
    + via("dc", "mscl", "v c",
          "|- ( ( S e. MetSp /\\ A e. V /\\ B e. V ) -> ( A C B ) e. RR )",
          "sm a b", "syl3anc")
    + via("sx", "ngpxms", "", "|- ( S e. NrmGrp -> S e. *MetSp )", "s",
          "syl")
    + via("d0", "xmsge0", "v c",
          "|- ( ( S e. *MetSp /\\ A e. V /\\ B e. V ) -> 0 <_ ( A C B ) )",
          "sx a b", "syl3anc")
    + via("ff", "ghmf", "v tb",
          "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )", "g", "syl")
    + [
        ("fa", "ffvelcdmd", "ff a"),
        ("fb", "ffvelcdmd", "ff b"),
    ] + via("tm", "ngpms", "", "|- ( T e. NrmGrp -> T e. MetSp )", "t", "syl")
    + via("fd", "mscl", "tb d",
          "|- ( ( T e. MetSp /\\ ( F ` A ) e. ( Base ` T ) /\\ "
          f"( F ` B ) e. ( Base ` T ) ) -> {FAB} e. RR )", "tm fa fb",
          "syl3anc")
    + [
        ("m", "lemul1ad", "nf r dc d0 le"),
        ("r1", "remulcld", "nf dc"),
        ("r2", "remulcld", "r dc"),
        ("qed", "letrd", "fd r1 r2 i m"),
    ],
)

ALL = [
    nmoile3, nmoile, nmoile2, nmoile1, nmolbb, nmoeq, nmoidle, nmoisle1,
    nmosubgle1, nghmneg, nmoneg, nmovsle, nmhmvsca, nmolip, nmodsle,
]
