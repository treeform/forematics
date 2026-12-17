"""Operator norm of homotheties and of maps on a trivial group, from Mathlib."""
AUTHOR = "opus"
OB = "Mathlib.Analysis.Normed.Operator.Basic"
CLM = "ContinuousLinearMap."
HN = ("n", "|- N = ( S normOp T )")
HV = ("v", "|- V = ( Base ` S )")
HL = ("l", "|- L = ( norm ` S )")
HM = ("m", "|- M = ( norm ` T )")
HZ = ("z", "|- .0. = ( 0g ` S )")
NG3 = "( S e. NrmGrp /\\ T e. NrmGrp /\\ F e. ( S GrpHom T ) )"
EQS = {
    "tb": "|- ( Base ` T ) = ( Base ` T )",
    "esn": "|- ( norm ` S ) = ( norm ` S )",
    "emt": "|- ( norm ` T ) = ( norm ` T )",
    "tz": "|- ( 0g ` T ) = ( 0g ` T )",
}


def eqids(*names):
    """Returns eqid steps for structure components not in the statement."""
    return [(n, "eqid", "", EQS[n]) for n in names]


def dvs(bound, names):
    """Returns distinct variable lines for bound variables."""
    items = [f"$d {' '.join(bound)} {v} $." for v in names]
    out = [items[0]]
    for item in items[1:]:
        if len(out[-1]) + len(item) + 6 <= 79:
            out[-1] += "  " + item
        else:
            out.append(item)
    return out


# nmoeqmul: homothety_norm.
X = "( ph /\\ x e. V )"
Y = f"( {X} /\\ -. x e. {{ .0. }} )"
MFX = "( M ` ( F ` x ) )"
LX = "( L ` x )"
NF = "( N ` F )"
ALLX = f"A. x e. V {MFX} <_ ( A x. {LX} )"
nmoeqmul = dict(
    label="nmoeqmul", lean=CLM + "homothety__norm", module=OB,
    text="A group homomorphism on a nontrivial normed group which multiplies "
    "every norm by ` A ` has operator norm ` A ` .  Compare ~ nmoid .",
    hyps=[HN, HV, HL, HM, HZ,
          ("1", "|- ( ph -> S e. NrmGrp )"),
          ("2", "|- ( ph -> T e. NrmGrp )"),
          ("3", "|- ( ph -> F e. ( S GrpHom T ) )"),
          ("4", "|- ( ph -> A e. RR )"),
          ("5", "|- ( ph -> { .0. } C. V )"),
          ("6", "|- ( ph -> A. x e. V\n      "
           "( M ` ( F ` x ) ) = ( A x. ( L ` x ) ) )")],
    dvlines=dvs(("x",), ("ph", "A", "F", "L", "M", "N", "S", "T", "V",
                         ".0.")),
    concl="|- ( ph -> ( N ` F ) = A )",
    steps=[
        ("e", "r19.21bi", "6", f"|- ( {X} -> {MFX} = ( A x. {LX} ) )"),
        ("xv", "simpr", "", f"|- ( {X} -> x e. V )"),
        ("s1", "adantr", "1", f"|- ( {X} -> S e. NrmGrp )"),
        ("t1", "adantr", "2", f"|- ( {X} -> T e. NrmGrp )"),
        ("lxi", "nmcl", "v l",
         f"|- ( ( S e. NrmGrp /\\ x e. V ) -> {LX} e. RR )"),
        ("lx", "syl2anc", "s1 xv lxi"),
    ] + eqids("tb") + [
        ("ffi", "ghmf", "v tb",
         "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )"),
        ("ff", "syl", "3 ffi"),
        ("ffx", "adantr", "ff",
         f"|- ( {X} -> F : V --> ( Base ` T ) )"),
        ("fx", "ffvelcdmd", "ffx xv"),
        ("mfxi", "nmcl", "tb m",
         f"|- ( ( T e. NrmGrp /\\ ( F ` x ) e. ( Base ` T ) ) -> "
         f"{MFX} e. RR )"),
        ("mfx", "syl2anc", "t1 fx mfxi"),
        ("mgei", "nmge0", "tb m",
         f"|- ( ( T e. NrmGrp /\\ ( F ` x ) e. ( Base ` T ) ) -> "
         f"0 <_ {MFX} )"),
        ("mge", "syl2anc", "t1 fx mgei"),
        ("pge", "breqtrd", "mge e"),
        # Context Y: x is a nonzero vector.
        ("ny", "simpr", "", f"|- ( {Y} -> -. x e. {{ .0. }} )"),
        ("vs", "velsn", "", "|- ( x e. { .0. } <-> x = .0. )"),
        ("nq", "sylnib", "ny vs"),
        ("ne", "neqned", "nq"),
        ("gti", "nmgt0", "v l z",
         f"|- ( ( S e. NrmGrp /\\ x e. V ) -> ( x =/= .0. <-> 0 < {LX} ) )"),
        ("gt1", "syl2anc", "s1 xv gti"),
        ("gt", "adantr", "gt1",
         f"|- ( {Y} -> ( x =/= .0. <-> 0 < {LX} ) )"),
        ("lpos", "mpbid", "ne gt"),
        ("lxy", "adantr", "lx", f"|- ( {Y} -> {LX} e. RR )"),
        ("lrp", "elrpd", "lxy lpos"),
        ("ay", "ad2antrr", "4", f"|- ( {Y} -> A e. RR )"),
        ("pgy", "adantr", "pge", f"|- ( {Y} -> 0 <_ ( A x. {LX} ) )"),
        ("a0y", "prodge0ld", "ay lrp pgy"),
        ("a0x", "ex", "a0y"),
        ("a0r", "rexlimdva", "a0x",
         f"|- ( ph -> ( E. x e. V -. x e. {{ .0. }} -> 0 <_ A ) )"),
        ("exi", "pssnel", "",
         f"|- ( {{ .0. }} C. V -> E. x ( x e. V /\\ -. x e. {{ .0. }} ) )"),
        ("ex1", "syl", "5 exi"),
        ("dr", "df-rex", "",
         f"|- ( E. x e. V -. x e. {{ .0. }} <-> "
         f"E. x ( x e. V /\\ -. x e. {{ .0. }} ) )"),
        ("ex2", "sylibr", "ex1 dr"),
        ("a0", "mpd", "ex2 a0r"),
        # Upper bound.
        ("lex", "eqled", "mfx e"),
        ("all", "ralrimiva", "lex", f"|- ( ph -> {ALLX} )"),
        ("lbi", "nmolb", "n v l m",
         f"|- ( ( {NG3} /\\ A e. RR /\\ 0 <_ A ) -> ( {ALLX} -> "
         f"{NF} <_ A ) )"),
        ("lb", "syl311anc", "1 2 3 4 a0 lbi"),
        ("le", "mpd", "all lb"),
        # The operator norm is finite.
        ("nci", "nmocl", "n", f"|- ( {NG3} -> {NF} e. RR* )"),
        ("nc", "syl3anc", "1 2 3 nci"),
        ("n0i", "nmoge0", "n", f"|- ( {NG3} -> 0 <_ {NF} )"),
        ("n0", "syl3anc", "1 2 3 n0i"),
        ("rri", "xrrege0", "",
         f"|- ( ( ( {NF} e. RR* /\\ A e. RR ) /\\ ( 0 <_ {NF} /\\ "
         f"{NF} <_ A ) ) -> {NF} e. RR )"),
        ("nr", "syl22anc", "nc 4 n0 le rri"),
        ("ngi", "isnghm2", "n",
         f"|- ( {NG3} -> ( F e. ( S NGHom T ) <-> {NF} e. RR ) )"),
        ("ngb", "syl3anc", "1 2 3 ngi"),
        ("ng", "mpbird", "nr ngb"),
        # Lower bound, at a nonzero vector.
        ("ngx", "adantr", "ng", f"|- ( {X} -> F e. ( S NGHom T ) )"),
        ("oii", "nmoi", "n v l m",
         f"|- ( ( F e. ( S NGHom T ) /\\ x e. V ) -> "
         f"{MFX} <_ ( {NF} x. {LX} ) )"),
        ("oi", "syl2anc", "ngx xv oii"),
        ("ox", "eqbrtrrd", "e oi"),
        ("oy", "adantr", "ox",
         f"|- ( {Y} -> ( A x. {LX} ) <_ ( {NF} x. {LX} ) )"),
        ("nry", "ad2antrr", "nr", f"|- ( {Y} -> {NF} e. RR )"),
        ("lm", "lemul1d", "ay nry lrp",
         f"|- ( {Y} -> ( A <_ {NF} <-> "
         f"( A x. {LX} ) <_ ( {NF} x. {LX} ) ) )"),
        ("gey", "mpbird", "oy lm"),
        ("gex", "ex", "gey"),
        ("ger", "rexlimdva", "gex",
         f"|- ( ph -> ( E. x e. V -. x e. {{ .0. }} -> A <_ {NF} ) )"),
        ("ge", "mpd", "ex2 ger"),
        ("ax", "rexrd", "4"),
        ("qed", "xrletrid", "nc ax le ge"),
    ],
)

# nmosn: opNorm_subsingleton.
P = f"( {NG3} /\\ V = {{ .0. }} )"
XP = f"( {P} /\\ x e. V )"
NS = "( norm ` S )"
NT = "( norm ` T )"
ALL0 = f"A. x e. V ( {NT} ` ( F ` x ) ) <_ ( 0 x. ( {NS} ` x ) )"
nmosn = dict(
    label="nmosn", lean=CLM + "opNorm__subsingleton", module=OB,
    text="A group homomorphism on a trivial normed group has operator "
    "norm zero.  Compare ~ nmo0 .",
    hyps=[HN, HV, HZ],
    dvlines=dvs(("x",), ("F", "N", "S", "T", "V", ".0.")),
    concl=f"|- ( {P} -> ( N ` F ) = 0 )",
    steps=[
        ("p3", "simpl", "", f"|- ( {P} -> {NG3} )"),
        ("s", "simp1d", "p3"),
        ("t", "simp2d", "p3"),
        ("g", "simp3d", "p3"),
        ("xv", "simpr", "", f"|- ( {XP} -> x e. V )"),
        ("vq", "simplr", "", f"|- ( {XP} -> V = {{ .0. }} )"),
        ("xs", "eleqtrd", "xv vq"),
        ("x0i", "elsni", "", "|- ( x e. { .0. } -> x = .0. )"),
        ("x0", "syl", "xs x0i"),
        ("fx0", "fveq2d", "x0",
         f"|- ( {XP} -> ( F ` x ) = ( F ` .0. ) )"),
    ] + eqids("tz", "esn", "emt", "tb") + [
        ("gx", "adantr", "g", f"|- ( {XP} -> F e. ( S GrpHom T ) )"),
        ("hidi", "ghmid", "z tz",
         "|- ( F e. ( S GrpHom T ) -> ( F ` .0. ) = ( 0g ` T ) )"),
        ("hid", "syl", "gx hidi"),
        ("fz", "eqtrd", "fx0 hid"),
        ("mf", "fveq2d", "fz",
         f"|- ( {XP} -> ( {NT} ` ( F ` x ) ) = ( {NT} ` ( 0g ` T ) ) )"),
        ("tx", "adantr", "t", f"|- ( {XP} -> T e. NrmGrp )"),
        ("n0i", "nm0", "emt tz",
         f"|- ( T e. NrmGrp -> ( {NT} ` ( 0g ` T ) ) = 0 )"),
        ("n0", "syl", "tx n0i"),
        ("mf0", "eqtrd", "mf n0"),
        ("sx", "adantr", "s", f"|- ( {XP} -> S e. NrmGrp )"),
        ("lxi", "nmcl", "v esn",
         f"|- ( ( S e. NrmGrp /\\ x e. V ) -> ( {NS} ` x ) e. RR )"),
        ("lx", "syl2anc", "sx xv lxi"),
        ("lc", "recnd", "lx"),
        ("z0", "mul02d", "lc",
         f"|- ( {XP} -> ( 0 x. ( {NS} ` x ) ) = 0 )"),
        ("eq", "eqtr4d", "mf0 z0"),
        ("ffi", "ghmf", "v tb",
         "|- ( F e. ( S GrpHom T ) -> F : V --> ( Base ` T ) )"),
        ("ff", "syl", "gx ffi"),
        ("fx", "ffvelcdmd", "ff xv"),
        ("mfxi", "nmcl", "tb emt",
         f"|- ( ( T e. NrmGrp /\\ ( F ` x ) e. ( Base ` T ) ) -> "
         f"( {NT} ` ( F ` x ) ) e. RR )"),
        ("mfx", "syl2anc", "tx fx mfxi"),
        ("lex", "eqled", "mfx eq"),
        ("all", "ralrimiva", "lex", f"|- ( {P} -> {ALL0} )"),
        ("r0", "0re", ""),
        ("r0p", "a1i", "r0", f"|- ( {P} -> 0 e. RR )"),
        ("z1", "0le0", ""),
        ("z1p", "a1i", "z1", f"|- ( {P} -> 0 <_ 0 )"),
        ("lbi", "nmolb", "n v esn emt",
         f"|- ( ( {NG3} /\\ 0 e. RR /\\ 0 <_ 0 ) -> ( {ALL0} -> "
         f"{NF} <_ 0 ) )"),
        ("lb", "syl311anc", "s t g r0p z1p lbi"),
        ("le", "mpd", "all lb"),
        ("nci", "nmocl", "n", f"|- ( {NG3} -> {NF} e. RR* )"),
        ("nc", "syl", "p3 nci"),
        ("gei", "nmoge0", "n", f"|- ( {NG3} -> 0 <_ {NF} )"),
        ("ge", "syl", "p3 gei"),
        ("zx", "0xr", ""),
        ("zxp", "a1i", "zx", f"|- ( {P} -> 0 e. RR* )"),
        ("qed", "xrletrid", "nc zxp le ge"),
    ],
)

ALL = [nmoeqmul, nmosn]
