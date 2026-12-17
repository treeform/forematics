"""Accessors of codes ` ( ( T NPair X ) + 1 ) ` : values of ` CTag ` ,
` CArg ` , ` CFst ` and ` CSnd ` , values on codes, recognising a code from
its tag, and bounds of the parts."""
AUTHOR = "opus"
MOD = None


def P(a, b):
    """Returns the pair of two expressions."""
    return f"( {a} NPair {b} )"


def code(t, a):
    """Returns the code with tag ` t ` and payload ` a ` ."""
    return f"( {P(t, a)} + 1 )"


def nn(*vs):
    """Returns the conjunction ` ( v e. NN0 /\\ ... ) ` ."""
    return "( " + " /\\ ".join(f"{v} e. NN0" for v in vs) + " )"


def thm(label, text, concl, steps, ante=None, dv=()):
    """Packs one theorem, closed when ` ante ` is given."""
    full = f"|- ( {ante} -> {concl} )" if ante else f"|- {concl}"
    text = text.replace("` X )", "`` X )")
    return dict(
        label=label, lean=None, module=MOD, text=text, hyps=[],
        concl=full, steps=steps, dvlines=list(dv),
    )


def cnv(a):
    """Returns the converse of ` NPair ` at ` a ` ."""
    return f"( `' NPair ` {a} )"


def fv(f, a):
    """Returns the function value ` ( f ` a ) ` ."""
    return f"( {f} ` {a} )"


X2 = "( NN0 X. NN0 )"
RN = "ran NPair"
XM = "( X - 1 )"
TG = fv("CTag", "X")
AG = fv("CArg", "X")
FS = fv("CFst", "X")
SN = fv("CSnd", "X")


def val(label, name, df, comp, inner, xinner):
    """The value of an accessor at a nonnegative integer, from its definition."""
    body = fv(comp, cnv(inner))
    xbody = fv(comp, cnv(xinner))
    if inner == "( x - 1 )":
        e1 = ("e1", "oveq1", "", f"|- ( x = X -> {inner} = {xinner} )")
    else:
        e1 = ("e1", "fveq2", "", f"|- ( x = X -> {inner} = {xinner} )")
    return thm(
        label,
        f"Value of ` {name} ` of ~ {df} at a nonnegative integer.",
        f"{fv(name, 'X')} = {xbody}",
        [
            e1,
            ("e2", "fveq2d", "e1", f"|- ( x = X -> {cnv(inner)} = "
             f"{cnv(xinner)} )"),
            ("e3", "fveq2d", "e2", f"|- ( x = X -> {body} = {xbody} )"),
            ("df", df, "", f"|- {name} = ( x e. NN0 |-> {body} )"),
            ("ex", "fvex", "", f"|- {xbody} e. _V"),
            ("qed", "fvmpt", "e3 df ex"),
        ],
        "X e. NN0", ["$d x X $."],
    )


ctagval = val("ctagval", "CTag", "df-ctag", "1st", "( x - 1 )", XM)
cargval = val("cargval", "CArg", "df-carg", "2nd", "( x - 1 )", XM)
cfstval = val("cfstval", "CFst", "df-cfst", "1st", "( CArg ` x )", AG)
csndval = val("csndval", "CSnd", "df-csnd", "2nd", "( CArg ` x )", AG)

TA = nn("T", "A")
PTA = P("T", "A")
CTA = code("T", "A")


def oncode(label, name, vref, comp, cnvref, res):
    """The tag or the argument of a code ` ( ( T NPair A ) + 1 ) ` ."""
    return thm(
        label,
        f"The value of ` {name} ` at the code ` ( ( T NPair A ) + 1 ) ` .",
        f"{fv(name, CTA)} = {res}",
        [
            ("c", "npaircl", "", f"|- ( {TA} -> {PTA} e. NN0 )"),
            ("pi", "peano2nn0", "", f"|- ( {PTA} e. NN0 -> {CTA} e. NN0 )"),
            ("p", "syl", "c pi"),
            ("vi", vref, "", f"|- ( {CTA} e. NN0 -> {fv(name, CTA)} = "
             f"{fv(comp, cnv(f'( {CTA} - 1 )'))} )"),
            ("v", "syl", "p vi"),
            ("cc", "nn0cnd", "c"),
            ("mi", "pncan1", "", f"|- ( {PTA} e. CC -> ( {CTA} - 1 ) = "
             f"{PTA} )"),
            ("m", "syl", "cc mi"),
            ("m2", "fveq2d", "m", f"|- ( {TA} -> {cnv(f'( {CTA} - 1 )')} = "
             f"{cnv(PTA)} )"),
            ("m3", "fveq2d", "m2", f"|- ( {TA} -> "
             f"{fv(comp, cnv(f'( {CTA} - 1 )'))} = {fv(comp, cnv(PTA))} )"),
            ("n", cnvref, "", f"|- ( {TA} -> {fv(comp, cnv(PTA))} = {res} )"),
            ("qed", "3eqtrd", "v m3 n"),
        ],
        TA,
    )


ctagcode = oncode("ctagcode", "CTag", "ctagval", "1st", "npaircnv1st", "T")
cargcode = oncode("cargcode", "CArg", "cargval", "2nd", "npaircnv2nd", "A")

TAB3 = "( T e. NN0 /\\ A e. NN0 /\\ B e. NN0 )"
PAB = P("A", "B")
PTAB = P("T", PAB)
CTAB = code("T", PAB)


def onpair(label, name, vref, comp, cnvref, res):
    """A part of the pair argument of ` ( ( T NPair ( A NPair B ) ) + 1 ) ` ."""
    return thm(
        label,
        f"The value of ` {name} ` at the code "
        "` ( ( T NPair ( A NPair B ) ) + 1 ) ` .",
        f"{fv(name, CTAB)} = {res}",
        [
            ("t", "simp1", "", f"|- ( {TAB3} -> T e. NN0 )"),
            ("a", "simp2", "", f"|- ( {TAB3} -> A e. NN0 )"),
            ("b", "simp3", "", f"|- ( {TAB3} -> B e. NN0 )"),
            ("abi", "npaircl", "", f"|- ( {nn('A', 'B')} -> {PAB} e. NN0 )"),
            ("ab", "syl2anc", "a b abi"),
            ("pi", "npaircl", "", f"|- ( {nn('T', PAB)} -> {PTAB} e. NN0 )"),
            ("p", "syl2anc", "t ab pi"),
            ("xi", "peano2nn0", "", f"|- ( {PTAB} e. NN0 -> {CTAB} e. NN0 )"),
            ("x", "syl", "p xi"),
            ("vi", vref, "", f"|- ( {CTAB} e. NN0 -> {fv(name, CTAB)} = "
             f"{fv(comp, cnv(fv('CArg', CTAB)))} )"),
            ("v", "syl", "x vi"),
            ("gi", "cargcode", "", f"|- ( {nn('T', PAB)} -> "
             f"{fv('CArg', CTAB)} = {PAB} )"),
            ("g", "syl2anc", "t ab gi"),
            ("g2", "fveq2d", "g", f"|- ( {TAB3} -> {cnv(fv('CArg', CTAB))} = "
             f"{cnv(PAB)} )"),
            ("g3", "fveq2d", "g2", f"|- ( {TAB3} -> "
             f"{fv(comp, cnv(fv('CArg', CTAB)))} = {fv(comp, cnv(PAB))} )"),
            ("ni", cnvref, "", f"|- ( {nn('A', 'B')} -> "
             f"{fv(comp, cnv(PAB))} = {res} )"),
            ("n", "syl2anc", "a b ni"),
            ("qed", "3eqtrd", "v g3 n"),
        ],
        TAB3,
    )


cfstcode = onpair("cfstcode", "CFst", "cfstval", "1st", "npaircnv1st", "A")
csndcode = onpair("csndcode", "CSnd", "csndval", "2nd", "npaircnv2nd", "B")

CA = cnv("A")
FA = fv("1st", CA)
SA = fv("2nd", CA)
NRA = f"-. A e. {RN}"


def comp0(label, comp, ref):
    """A component of the converse of ` NPair ` outside its range is empty."""
    return thm(
        label,
        f"Outside the range of ` NPair ` , the ` {comp} ` component of its "
        "converse is the empty set.",
        f"{fv(comp, CA)} = (/)",
        [
            ("r", "df-rn", "", f"|- {RN} = dom `' NPair"),
            ("e", "eleq2i", "r", f"|- ( A e. {RN} <-> A e. dom `' NPair )"),
            ("n", "notbii", "e"),
            ("di", "ndmfv", "", f"|- ( -. A e. dom `' NPair -> {CA} = (/) )"),
            ("d", "sylbi", "n di"),
            ("f", "fveq2d", "d", f"|- ( {NRA} -> {fv(comp, CA)} = "
             f"{fv(comp, '(/)')} )"),
            ("z", ref, ""),
            ("qed", "eqtrdi", "f z"),
        ],
        NRA,
    )


ccode1st0 = comp0("ccode1st0", "1st", "1st0")
ccode2nd0 = comp0("ccode2nd0", "2nd", "2nd0")


def compdm(label, comp, ref):
    """A complex component of the converse of ` NPair ` forces the range."""
    c = fv(comp, CA)
    return thm(
        label,
        f"If the ` {comp} ` component of the converse of ` NPair ` at ` A ` "
        "is a complex number, then ` A ` is in the range of ` NPair ` .",
        f"A e. {RN}",
        [
            ("z", ref, "", f"|- ( {NRA} -> {c} = (/) )"),
            ("n", "0ncn", ""),
            ("ei", "eleq1", "", f"|- ( {c} = (/) -> ( {c} e. CC <-> "
             "(/) e. CC ) )"),
            ("e", "mtbiri", "n ei"),
            ("s", "syl", "z e"),
            ("qed", "con4i", "s"),
        ],
        f"{c} e. CC",
    )


ccodedm = compdm("ccodedm", "1st", "ccode1st0")
ccodedm2 = compdm("ccodedm2", "2nd", "ccode2nd0")

RA = f"A e. {RN}"
ccodern = thm(
    "ccodern",
    "An element of the range of ` NPair ` is the pair of the components of "
    "its converse, which are nonnegative integers.",
    f"( {FA} e. NN0 /\\ {SA} e. NN0 /\\ A = {P(FA, SA)} )",
    [
        ("f1", "npairf1", ""),
        ("foi", "f1f1orn", "", f"|- ( NPair : {X2} -1-1-> NN0 -> "
         f"NPair : {X2} -1-1-onto-> {RN} )"),
        ("fo", "ax-mp", "f1 foi"),
        ("fa", "a1i", "fo", f"|- ( {RA} -> NPair : {X2} -1-1-onto-> {RN} )"),
        ("i", "id", "", f"|- ( {RA} -> {RA} )"),
        ("di", "f1ocnvdm", "", f"|- ( ( NPair : {X2} -1-1-onto-> {RN} /\\ "
         f"{RA} ) -> {CA} e. {X2} )"),
        ("d", "syl2anc", "fa i di"),
        ("fi", "xp1st", "", f"|- ( {CA} e. {X2} -> {FA} e. NN0 )"),
        ("f", "syl", "d fi"),
        ("si", "xp2nd", "", f"|- ( {CA} e. {X2} -> {SA} e. NN0 )"),
        ("s", "syl", "d si"),
        ("vi", "f1ocnvfv2", "", f"|- ( ( NPair : {X2} -1-1-onto-> {RN} /\\ "
         f"{RA} ) -> ( NPair ` {CA} ) = A )"),
        ("v", "syl2anc", "fa i vi"),
        ("wi", "npairfv", "", f"|- ( {CA} e. {X2} -> ( NPair ` {CA} ) = "
         f"{P(FA, SA)} )"),
        ("w", "syl", "d wi"),
        ("e", "eqtr3d", "v w"),
        ("qed", "3jca", "f s e"),
    ],
    RA,
)

CXM = cnv(XM)
FX = fv("1st", CXM)
SX = fv("2nd", CXM)
CODEX = f"X = {code(TG, AG)}"
TAGC = f"( X e. NN0 /\\ {TG} e. CC )"
CONC3 = f"( {TG} e. NN0 /\\ {AG} e. NN0 /\\ {CODEX} )"

ccodetag = thm(
    "ccodetag",
    "A nonnegative integer whose tag ` ( CTag ` X ) ` is a complex number "
    "is a code with that tag and the argument ` ( CArg ` X ) ` .",
    CONC3,
    [
        ("x", "simpl", "", f"|- ( {TAGC} -> X e. NN0 )"),
        ("h", "simpr", "", f"|- ( {TAGC} -> {TG} e. CC )"),
        ("tvi", "ctagval", "", f"|- ( X e. NN0 -> {TG} = {FX} )"),
        ("tv", "syl", "x tvi"),
        ("avi", "cargval", "", f"|- ( X e. NN0 -> {AG} = {SX} )"),
        ("av", "syl", "x avi"),
        ("fc", "eqeltrrd", "tv h"),
        ("rni", "ccodedm", "", f"|- ( {FX} e. CC -> {XM} e. {RN} )"),
        ("rn", "syl", "fc rni"),
        ("ri", "ccodern", "", f"|- ( {XM} e. {RN} -> ( {FX} e. NN0 /\\ "
         f"{SX} e. NN0 /\\ {XM} = {P(FX, SX)} ) )"),
        ("r", "syl", "rn ri"),
        ("r1", "simp1d", "r"),
        ("r2", "simp2d", "r"),
        ("r3", "simp3d", "r"),
        ("t", "eqeltrd", "tv r1"),
        ("a", "eqeltrd", "av r2"),
        ("xc", "nn0cnd", "x"),
        ("ni", "npcan1", "", f"|- ( X e. CC -> ( {XM} + 1 ) = X )"),
        ("n", "syl", "xc ni"),
        ("p", "oveq12d", "tv av", f"|- ( {TAGC} -> {P(TG, AG)} = "
         f"{P(FX, SX)} )"),
        ("y", "eqtr4d", "r3 p"),
        ("y1", "oveq1d", "y", f"|- ( {TAGC} -> ( {XM} + 1 ) = "
         f"{code(TG, AG)} )"),
        ("e", "eqtr3d", "n y1"),
        ("qed", "3jca", "t a e"),
    ],
    TAGC,
)

ctagdich = thm(
    "ctagdich",
    "The tag ` ( CTag ` X ) ` of a nonnegative integer is either a "
    "nonnegative integer or the empty set.",
    f"( {TG} e. NN0 \\/ {TG} = (/) )",
    [
        ("tv", "ctagval", "", f"|- ( X e. NN0 -> {TG} = {FX} )"),
        ("ri", "ccodern", "", f"|- ( {XM} e. {RN} -> ( {FX} e. NN0 /\\ "
         f"{SX} e. NN0 /\\ {XM} = {P(FX, SX)} ) )"),
        ("r1", "simp1d", "ri"),
        ("e1", "eleq1d", "tv", f"|- ( X e. NN0 -> ( {TG} e. NN0 <-> "
         f"{FX} e. NN0 ) )"),
        ("p1", "imbitrrid", "r1 e1"),
        ("o1", "orc", "", f"|- ( {TG} e. NN0 -> ( {TG} e. NN0 \\/ "
         f"{TG} = (/) ) )"),
        ("q1", "syl6", "p1 o1"),
        ("zi", "ccode1st0", "", f"|- ( -. {XM} e. {RN} -> {FX} = (/) )"),
        ("e2", "eqeq1d", "tv", f"|- ( X e. NN0 -> ( {TG} = (/) <-> "
         f"{FX} = (/) ) )"),
        ("p2", "imbitrrid", "zi e2"),
        ("o2", "olc", "", f"|- ( {TG} = (/) -> ( {TG} e. NN0 \\/ "
         f"{TG} = (/) ) )"),
        ("q2", "syl6", "p2 o2"),
        ("qed", "pm2.61d", "q1 q2"),
    ],
    "X e. NN0",
)

ccode0nxr = thm(
    "ccode0nxr",
    "The empty set is not an extended real number.  Used to show that a tag "
    "below a bound is a nonnegative integer, see ~ ctagltnn0 .",
    "-. (/) e. RR*",
    [
        ("n", "0ncn", ""),
        ("ri", "recn", "", "|- ( (/) e. RR -> (/) e. CC )"),
        ("r", "mto", "n ri"),
        ("p0", "pwne0", "", "|- ~P U. CC =/= (/)"),
        ("pd", "df-pnf", ""),
        ("p1", "eqnetri", "pd p0"),
        ("p2", "necomi", "p1"),
        ("p", "neii", "p2"),
        ("m0", "pwne0", "", "|- ~P +oo =/= (/)"),
        ("md", "df-mnf", ""),
        ("m1", "eqnetri", "md m0"),
        ("m2", "necomi", "m1"),
        ("m", "neii", "m2"),
        ("a", "3pm3.2i", "r p m"),
        ("o", "3ioran", "", "|- ( -. ( (/) e. RR \\/ (/) = +oo \\/ "
         "(/) = -oo ) <-> ( -. (/) e. RR /\\ -. (/) = +oo /\\ "
         "-. (/) = -oo ) )"),
        ("b", "mpbir", "a o"),
        ("x", "elxr", "", "|- ( (/) e. RR* <-> ( (/) e. RR \\/ (/) = +oo "
         "\\/ (/) = -oo ) )"),
        ("qed", "mtbir", "b x"),
    ],
)

LTA = f"( X e. NN0 /\\ {TG} < A )"
ctagltnn0 = thm(
    "ctagltnn0",
    "A tag ` ( CTag ` X ) ` that is less than something is a nonnegative "
    "integer.",
    f"{TG} e. NN0",
    [
        ("x", "simpl", "", f"|- ( {LTA} -> X e. NN0 )"),
        ("l", "simpr", "", f"|- ( {LTA} -> {TG} < A )"),
        ("lt", "ltrelxr", ""),
        ("bi", "brel", "lt", f"|- ( {TG} < A -> ( {TG} e. RR* /\\ "
         "A e. RR* ) )"),
        ("b", "syl", "l bi"),
        ("bx", "simpld", "b"),
        ("n", "ccode0nxr", ""),
        ("ei", "eleq1", "", f"|- ( {TG} = (/) -> ( {TG} e. RR* <-> "
         "(/) e. RR* ) )"),
        ("e", "mtbiri", "n ei"),
        ("c", "con2i", "e"),
        ("ne", "syl", "bx c"),
        ("di", "ctagdich", "", f"|- ( X e. NN0 -> ( {TG} e. NN0 \\/ "
         f"{TG} = (/) ) )"),
        ("d", "syl", "x di"),
        ("oi", "orel2", "", f"|- ( -. {TG} = (/) -> ( ( {TG} e. NN0 \\/ "
         f"{TG} = (/) ) -> {TG} e. NN0 ) )"),
        ("o", "syl", "ne oi"),
        ("qed", "mpd", "d o"),
    ],
    LTA,
)

ccodetaglt = thm(
    "ccodetaglt",
    "A nonnegative integer whose tag ` ( CTag ` X ) ` is less than something "
    "is a code, see ~ ccodetag .",
    CONC3,
    [
        ("x", "simpl", "", f"|- ( {LTA} -> X e. NN0 )"),
        ("t", "ctagltnn0", "", f"|- ( {LTA} -> {TG} e. NN0 )"),
        ("tc", "nn0cnd", "t"),
        ("ci", "ccodetag", "", f"|- ( {TAGC} -> {CONC3} )"),
        ("qed", "syl2anc", "x tc ci"),
    ],
    LTA,
)

EQA = f"( X e. NN0 /\\ {TG} = A /\\ A e. CC )"
ccodetageq = thm(
    "ccodetageq",
    "A nonnegative integer whose tag ` ( CTag ` X ) ` equals a complex "
    "number is a code, see ~ ccodetag .",
    CONC3,
    [
        ("x", "simp1", "", f"|- ( {EQA} -> X e. NN0 )"),
        ("e", "simp2", "", f"|- ( {EQA} -> {TG} = A )"),
        ("a", "simp3", "", f"|- ( {EQA} -> A e. CC )"),
        ("tc", "eqeltrd", "e a"),
        ("ci", "ccodetag", "", f"|- ( {TAGC} -> {CONC3} )"),
        ("qed", "syl2anc", "x tc ci"),
    ],
    EQA,
)

CA2 = cnv(AG)
F2 = fv("1st", CA2)
S2 = fv("2nd", CA2)
CODEP = f"X = {code(TG, P(FS, SN))}"
CONC5 = f"( {FS} e. NN0 /\\ {SN} e. NN0 /\\ {CODEP} )"


def pairthm(label, part, dmref):
    """A code whose tag and one part are complex has a pair argument."""
    pv = FS if part == "CFst" else SN
    pc = F2 if part == "CFst" else S2
    ante = f"( X e. NN0 /\\ {TG} e. CC /\\ {pv} e. CC )"
    other = "~ ccodepair" if part == "CSnd" else "~ ccodepair2"
    return thm(
        label,
        f"A nonnegative integer whose tag ` ( CTag ` X ) ` and part "
        f"` ( {part} ` X ) ` are complex numbers is a code whose argument is "
        f"a pair, see also {other} .",
        CONC5,
        [
            ("x", "simp1", "", f"|- ( {ante} -> X e. NN0 )"),
            ("h", "simp2", "", f"|- ( {ante} -> {TG} e. CC )"),
            ("k", "simp3", "", f"|- ( {ante} -> {pv} e. CC )"),
            ("ci", "ccodetag", "", f"|- ( {TAGC} -> {CONC3} )"),
            ("c", "syl2anc", "x h ci"),
            ("c3", "simp3d", "c"),
            ("fvi", "cfstval", "", f"|- ( X e. NN0 -> {FS} = {F2} )"),
            ("fv", "syl", "x fvi"),
            ("svi", "csndval", "", f"|- ( X e. NN0 -> {SN} = {S2} )"),
            ("sv", "syl", "x svi"),
            ("pc", "eqeltrrd", "fv k" if part == "CFst" else "sv k"),
            ("rni", dmref, "", f"|- ( {pc} e. CC -> {AG} e. {RN} )"),
            ("rn", "syl", "pc rni"),
            ("ri", "ccodern", "", f"|- ( {AG} e. {RN} -> ( {F2} e. NN0 /\\ "
             f"{S2} e. NN0 /\\ {AG} = {P(F2, S2)} ) )"),
            ("r", "syl", "rn ri"),
            ("r1", "simp1d", "r"),
            ("r2", "simp2d", "r"),
            ("r3", "simp3d", "r"),
            ("f", "eqeltrd", "fv r1"),
            ("s", "eqeltrd", "sv r2"),
            ("p", "oveq12d", "fv sv", f"|- ( {ante} -> {P(FS, SN)} = "
             f"{P(F2, S2)} )"),
            ("y", "eqtr4d", "r3 p"),
            ("y1", "oveq2d", "y", f"|- ( {ante} -> {P(TG, AG)} = "
             f"{P(TG, P(FS, SN))} )"),
            ("y2", "oveq1d", "y1", f"|- ( {ante} -> {code(TG, AG)} = "
             f"{code(TG, P(FS, SN))} )"),
            ("e", "eqtrd", "c3 y2"),
            ("qed", "3jca", "f s e"),
        ],
        ante,
    )


ccodepair = pairthm("ccodepair", "CFst", "ccodedm")
ccodepair2 = pairthm("ccodepair2", "CSnd", "ccodedm2")

carglt = thm(
    "carglt",
    "The argument ` ( CArg ` X ) ` of a code is less than the code.",
    f"{AG} < X",
    [
        ("ci", "ccodetag", "", f"|- ( {TAGC} -> {CONC3} )"),
        ("t", "simp1d", "ci"),
        ("a", "simp2d", "ci"),
        ("e", "simp3d", "ci"),
        ("li", "npaircodegt", "", f"|- ( {nn(TG, AG)} -> {AG} < "
         f"{code(TG, AG)} )"),
        ("l", "syl2anc", "t a li"),
        ("qed", "breqtrrd", "l e"),
    ],
    TAGC,
)


def partlt(label, part, which, pref):
    """A part of the pair argument of a code is less than the code."""
    pv = FS if which == "CFst" else SN
    small = FS if part == "CFst" else SN
    ante = f"( X e. NN0 /\\ {TG} e. CC /\\ {pv} e. CC )"
    gt = "npairnestgt1" if part == "CFst" else "npairnestgt2"
    TABP = f"( {TG} e. NN0 /\\ {nn(FS, SN)} )"
    return thm(
        label,
        f"The part ` ( {part} ` X ) ` of the argument of a code is less than "
        f"the code, under the premises of ~ {pref} .",
        f"{small} < X",
        [
            ("x", "simp1", "", f"|- ( {ante} -> X e. NN0 )"),
            ("h", "simp2", "", f"|- ( {ante} -> {TG} e. CC )"),
            ("ci", "ccodetag", "", f"|- ( {TAGC} -> {CONC3} )"),
            ("c", "syl2anc", "x h ci"),
            ("t", "simp1d", "c"),
            ("pi", pref, "", f"|- ( {ante} -> {CONC5} )"),
            ("f", "simp1d", "pi"),
            ("s", "simp2d", "pi"),
            ("e", "simp3d", "pi"),
            ("fs", "jca", "f s"),
            ("tfs", "jca", "t fs"),
            ("li", gt, "", f"|- ( {TABP} -> {small} < "
             f"{code(TG, P(FS, SN))} )"),
            ("l", "syl", "tfs li"),
            ("qed", "breqtrrd", "l e"),
        ],
        ante,
    )


cfstlt = partlt("cfstlt", "CFst", "CFst", "ccodepair")
csndlt = partlt("csndlt", "CSnd", "CFst", "ccodepair")
cfstlt2 = partlt("cfstlt2", "CFst", "CSnd", "ccodepair2")
csndlt2 = partlt("csndlt2", "CSnd", "CSnd", "ccodepair2")

ALL = [
    ctagval, cargval, cfstval, csndval, ctagcode, cargcode, cfstcode,
    csndcode, ccode1st0, ccode2nd0, ccodedm, ccodedm2, ccodern, ccodetag,
    ctagdich, ccode0nxr, ctagltnn0, ccodetaglt, ccodetageq, ccodepair,
    ccodepair2, carglt, cfstlt, csndlt, cfstlt2, csndlt2,
]
