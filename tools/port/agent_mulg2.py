"""Group multiples: open zpow rows, and monoid power facts by induction."""
AUTHOR = "opus"
GBASIC = "Mathlib.Algebra.Group.Basic"
GMON = "Mathlib.Algebra.Group.Monoid"
SEMI = "Mathlib.Algebra.Group.Semiconj.Defs"
COMM = "Mathlib.Algebra.Group.Commute.Defs"
HB = "|- B = ( Base ` G )"
HP = "|- .+ = ( +g ` G )"
HT = "|- .x. = ( .g ` G )"
HI = "|- I = ( invg ` G )"
HZ = "|- .0. = ( 0g ` G )"
NAMES = {"b": HB, "p": HP, "t": HT, "i": HI, "o": HZ}
Z0 = "( 0g ` G )"


def add(a, b):
    """Returns the sum of two expressions."""
    return f"( {a} .+ {b} )"


def mul(n, a):
    """Returns a group multiple of an expression."""
    return f"( {n} .x. {a} )"


def thm(label, lean, module, text, hyps, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text,
        hyps=[(c, NAMES[c]) for c in hyps],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def render(t, v):
    """Renders a term tree, putting ` v ` for the induction variable."""
    if t == "#":
        return v
    if isinstance(t, str):
        return t
    return f"( {render(t[0], v)} {t[1]} {render(t[2], v)} )"


def has(t):
    """Tells whether a term tree contains the induction variable."""
    if t == "#":
        return True
    if isinstance(t, str):
        return False
    return has(t[0]) or has(t[2])


def eqsteps(tag, t, v):
    """Steps proving ` ( x = v -> t(x) = t(v) ) ` for a term with ` x ` ."""
    hyp = f"x = {v}"
    if t == "#":
        return [(tag, "id", "", f"|- ( {hyp} -> {hyp} )")]
    a, op, b = t
    if has(a) and has(b):
        steps = eqsteps(tag + "l", a, v) + eqsteps(tag + "r", b, v)
        return steps + [(tag, "oveq12d", f"{tag}l {tag}r", f"|- ( {hyp} -> "
                         f"{render(t, 'x')} = {render(t, v)} )")]
    if has(a):
        return eqsteps(tag + "l", a, v) + [
            (tag, "oveq1d", tag + "l", f"|- ( {hyp} -> "
             f"{render(t, 'x')} = {render(t, v)} )")]
    return eqsteps(tag + "r", b, v) + [
        (tag, "oveq2d", tag + "r", f"|- ( {hyp} -> "
         f"{render(t, 'x')} = {render(t, v)} )")]


def subst(tag, lhs, rhs, v):
    """Steps proving the substitution hypothesis ` ( x = v -> ( ps <-> .. ) ) ` ."""
    if has(rhs):
        return eqsteps(tag + "a", lhs, v) + eqsteps(tag + "b", rhs, v) + [
            (tag, "eqeq12d", f"{tag}a {tag}b")]
    return eqsteps(tag + "a", lhs, v) + [(tag, "eqeq1d", f"{tag}a",
                                          f"|- ( x = {v} -> ( "
                                          f"{render(lhs, 'x')} = {rhs} <-> "
                                          f"{render(lhs, v)} = {rhs} ) )")]


def induct(ph, lhs, rhs, base, step):
    """Steps of an induction on ` NN0 ` with ` nn0indd ` .

    The motive is ` lhs = rhs ` with ` # ` standing for the variable, ` base `
    proves it at 0 from ` ph ` , and ` step ` proves it at ` ( y + 1 ) ` from
    ` ( ( ph /\\ y e. NN0 ) /\\ th ) ` .  The last step is ` ind ` .
    """
    return (
        subst("h0", lhs, rhs, "0") + subst("hy", lhs, rhs, "y")
        + subst("h1", lhs, rhs, "( y + 1 )") + subst("hn", lhs, rhs, "N")
        + base + step
        + [("ind", "nn0indd", "h0 hy h1 hn base step")]
    )


def dvs(*names):
    """Distinct variable lines for the induction variables ` x ` and ` y ` ."""
    return [f"$d x y {n} $." for n in names]


G4 = "( G e. Grp /\\ ( M e. ZZ /\\ N e. ZZ /\\ X e. B ) )"
IX = "( I ` X )"

mulginvsub = thm(
    "mulginvsub", "inv__pow__sub", GBASIC,
    "Group multiple of an inverse by a difference of integers.  Mathlib "
    "states this for natural numbers ` N <_ M ` .  Compare ~ mulgsubdir2 .",
    "btpi", G4, f"{mul('( M - N )', IX)} = "
    f"{add(f'( I ` {mul('M', 'X')} )', mul('N', 'X'))}",
    [
        ("g", "simpl", "", f"|- ( {G4} -> G e. Grp )"),
        ("m", "simpr1", "", f"|- ( {G4} -> M e. ZZ )"),
        ("n", "simpr2", "", f"|- ( {G4} -> N e. ZZ )"),
        ("x", "simpr3", "", f"|- ( {G4} -> X e. B )"),
        ("ixi", "grpinvcl", "b i", f"|- ( ( G e. Grp /\\ X e. B ) -> "
         f"{IX} e. B )"),
        ("ix", "syl2anc", "g x ixi"),
        ("si", "mulgsubdir2", "b t p i", f"|- ( ( G e. Grp /\\ ( M e. ZZ /\\ "
         f"N e. ZZ /\\ {IX} e. B ) ) -> {mul('( M - N )', IX)} = "
         f"{add(mul('M', IX), f'( I ` {mul('N', IX)} )')} )"),
        ("s", "syl13anc", "g m n ix si"),
        ("cmi", "mulginvcom", "b t i", f"|- ( ( G e. Grp /\\ M e. ZZ /\\ "
         f"X e. B ) -> {mul('M', IX)} = ( I ` {mul('M', 'X')} ) )"),
        ("cm", "syl3anc", "g m x cmi"),
        ("cni", "mulginvcom", "b t i", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ "
         f"X e. B ) -> {mul('N', IX)} = ( I ` {mul('N', 'X')} ) )"),
        ("cn", "syl3anc", "g n x cni"),
        ("fn", "fveq2d", "cn", f"|- ( {G4} -> ( I ` {mul('N', IX)} ) = "
         f"( I ` ( I ` {mul('N', 'X')} ) ) )"),
        ("cli", "mulgcl", "b t", f"|- ( ( G e. Grp /\\ N e. ZZ /\\ X e. B ) "
         f"-> {mul('N', 'X')} e. B )"),
        ("cl", "syl3anc", "g n x cli"),
        ("iii", "grpinvinv", "b i", f"|- ( ( G e. Grp /\\ {mul('N', 'X')} "
         f"e. B ) -> ( I ` ( I ` {mul('N', 'X')} ) ) = {mul('N', 'X')} )"),
        ("ii", "syl2anc", "g cl iii"),
        ("e", "eqtrd", "fn ii"),
        ("o", "oveq12d", "cm e", f"|- ( {G4} -> "
         f"{add(mul('M', IX), f'( I ` {mul('N', IX)} )')} = "
         f"{add(f'( I ` {mul('M', 'X')} )', mul('N', 'X'))} )"),
        ("qed", "eqtrd", "s o"),
    ],
)

G3 = "( G e. Grp /\\ N e. ZZ /\\ X e. B )"
OX = "( ( od ` G ) ` X )"
AN = "( abs ` N )"

mulgabseq0 = thm(
    "mulgabseq0", "pow__natAbs__eq__one", GBASIC,
    "A group multiple by the absolute value of an integer is the identity "
    "exactly when the multiple by the integer is.  Compare ~ mulgabsinv .",
    "bto", G3, f"( {mul(AN, 'X')} = .0. <-> {mul('N', 'X')} = .0. )",
    [
        ("g", "simp1", "", f"|- ( {G3} -> G e. Grp )"),
        ("n", "simp2", "", f"|- ( {G3} -> N e. ZZ )"),
        ("x", "simp3", "", f"|- ( {G3} -> X e. B )"),
        ("oe", "eqid", "", "|- ( od ` G ) = ( od ` G )"),
        ("oci", "odcl", "b oe", f"|- ( X e. B -> {OX} e. NN0 )"),
        ("oc", "syl", "x oci"),
        ("oz", "nn0zd", "oc"),
        ("ani", "nn0abscl", "", f"|- ( N e. ZZ -> {AN} e. NN0 )"),
        ("an", "syl", "n ani"),
        ("az", "nn0zd", "an"),
        ("d1i", "oddvds", "b oe t o", f"|- ( ( G e. Grp /\\ X e. B /\\ "
         f"N e. ZZ ) -> ( {OX} || N <-> {mul('N', 'X')} = .0. ) )"),
        ("d1", "syl3anc", "g x n d1i"),
        ("d2i", "oddvds", "b oe t o", f"|- ( ( G e. Grp /\\ X e. B /\\ "
         f"{AN} e. ZZ ) -> ( {OX} || {AN} <-> {mul(AN, 'X')} = .0. ) )"),
        ("d2", "syl3anc", "g x az d2i"),
        ("dai", "dvdsabsb", "", f"|- ( ( {OX} e. ZZ /\\ N e. ZZ ) -> "
         f"( {OX} || N <-> {OX} || {AN} ) )"),
        ("da", "syl2anc", "oz n dai"),
        ("qed", "3bitr3rd", "da d1 d2"),
    ],
)

GM = ("( G e. Mnd /\\ ( N e. NN0 /\\ M e. NN ) /\\ "
      "( X e. B /\\ ( M .x. X ) = .0. ) )")
FL = "( |_ ` ( N / M ) )"
NM = "( N mod M )"

mndmulgmodid = thm(
    "mndmulgmodid", "pow__eq__pow__mod", GBASIC,
    "Casting out multiples of a period leaves a monoid multiple "
    "unchanged.  Compare ~ mulgmodid and ~ odmodnn0 .",
    "botp", GM, f"{mul(NM, 'X')} = {mul('N', 'X')}",
    [
        ("g", "simp1", "", f"|- ( {GM} -> G e. Mnd )"),
        ("n", "simp2l", "", f"|- ( {GM} -> N e. NN0 )"),
        ("m", "simp2r", "", f"|- ( {GM} -> M e. NN )"),
        ("x", "simp3l", "", f"|- ( {GM} -> X e. B )"),
        ("h", "simp3r", "", f"|- ( {GM} -> ( M .x. X ) = .0. )"),
        ("nri", "nn0re", "", "|- ( N e. NN0 -> N e. RR )"),
        ("nr", "syl", "n nri"),
        ("mri", "nnrp", "", "|- ( M e. NN -> M e. RR+ )"),
        ("mr", "syl", "m mri"),
        ("m0i", "nnnn0", "", "|- ( M e. NN -> M e. NN0 )"),
        ("m0", "syl", "m m0i"),
        ("fli", "fldivnn0", "", f"|- ( ( N e. NN0 /\\ M e. NN ) -> "
         f"{FL} e. NN0 )"),
        ("fl", "syl2anc", "n m fli"),
        ("nz", "nn0zd", "n"),
        ("mdi", "zmodcl", "", f"|- ( ( N e. ZZ /\\ M e. NN ) -> "
         f"{NM} e. NN0 )"),
        ("md", "syl2anc", "nz m mdi"),
        ("pi", "nn0mulcl", "", f"|- ( ( {FL} e. NN0 /\\ M e. NN0 ) -> "
         f"( {FL} x. M ) e. NN0 )"),
        ("pr", "syl2anc", "fl m0 pi"),
        ("eqi", "flpmodeq", "", f"|- ( ( N e. RR /\\ M e. RR+ ) -> "
         f"( ( {FL} x. M ) + {NM} ) = N )"),
        ("eq", "syl2anc", "nr mr eqi"),
        ("o1", "oveq1d", "eq", f"|- ( {GM} -> "
         f"{mul(f'( ( {FL} x. M ) + {NM} )', 'X')} = {mul('N', 'X')} )"),
        ("di", "mulgnn0dir", "b t p", f"|- ( ( G e. Mnd /\\ ( ( {FL} x. M ) "
         f"e. NN0 /\\ {NM} e. NN0 /\\ X e. B ) ) -> "
         f"{mul(f'( ( {FL} x. M ) + {NM} )', 'X')} = "
         f"{add(mul(f'( {FL} x. M )', 'X'), mul(NM, 'X'))} )"),
        ("d", "syl13anc", "g pr md x di"),
        ("asi", "mulgnn0ass", "b t", f"|- ( ( G e. Mnd /\\ ( {FL} e. NN0 /\\ "
         f"M e. NN0 /\\ X e. B ) ) -> {mul(f'( {FL} x. M )', 'X')} = "
         f"{mul(FL, mul('M', 'X'))} )"),
        ("as", "syl13anc", "g fl m0 x asi"),
        ("ho", "oveq2d", "h", f"|- ( {GM} -> {mul(FL, mul('M', 'X'))} = "
         f"{mul(FL, '.0.')} )"),
        ("zi", "mulgnn0z", "b t o", f"|- ( ( G e. Mnd /\\ {FL} e. NN0 ) -> "
         f"{mul(FL, '.0.')} = .0. )"),
        ("z", "syl2anc", "g fl zi"),
        ("e0", "3eqtrd", "as ho z"),
        ("o2", "oveq1d", "e0", f"|- ( {GM} -> "
         f"{add(mul(f'( {FL} x. M )', 'X'), mul(NM, 'X'))} = "
         f"{add('.0.', mul(NM, 'X'))} )"),
        ("cli", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ {NM} e. NN0 /\\ "
         f"X e. B ) -> {mul(NM, 'X')} e. B )"),
        ("cl", "syl3anc", "g md x cli"),
        ("li", "mndlid", "b p o", f"|- ( ( G e. Mnd /\\ {mul(NM, 'X')} e. B )"
         f" -> {add('.0.', mul(NM, 'X'))} = {mul(NM, 'X')} )"),
        ("l", "syl2anc", "g cl li"),
        ("e", "3eqtrd", "d o2 l"),
        ("qed", "eqtr3d", "e o1"),
    ],
)

# SemiconjBy.pow_right by induction on the exponent.
PS = "( G e. Mnd /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) /\\ ( X .+ Y ) = ( Z .+ X ) )"
AS = ("( ( G e. Mnd /\\ N e. NN0 /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) ) /\\ "
      "( X .+ Y ) = ( Z .+ X ) )")
SL = ("X", ".+", ("#", ".x.", "Y"))
SR = (("#", ".x.", "Z"), ".+", "X")
TH = f"{render(SL, 'y')} = {render(SR, 'y')}"
CS = f"( ( {PS} /\\ y e. NN0 ) /\\ {TH} )"
YY, YZ = mul("y", "Y"), mul("y", "Z")
Y1Y, Y1Z = mul("( y + 1 )", "Y"), mul("( y + 1 )", "Z")


semibase = [
    ("bg", "simp1", "", f"|- ( {PS} -> G e. Mnd )"),
    ("bx", "simp21", "", f"|- ( {PS} -> X e. B )"),
    ("by", "simp22", "", f"|- ( {PS} -> Y e. B )"),
    ("bz", "simp23", "", f"|- ( {PS} -> Z e. B )"),
    ("ze", "eqid", "", f"|- {Z0} = {Z0}"),
    ("b0yi", "mulg0", "b ze t", f"|- ( Y e. B -> ( 0 .x. Y ) = {Z0} )"),
    ("b0y", "syl", "by b0yi"),
    ("b0zi", "mulg0", "b ze t", f"|- ( Z e. B -> ( 0 .x. Z ) = {Z0} )"),
    ("b0z", "syl", "bz b0zi"),
    ("bl1", "oveq2d", "b0y", f"|- ( {PS} -> ( X .+ ( 0 .x. Y ) ) = "
     f"( X .+ {Z0} ) )"),
    ("bl2i", "mndrid", "b p ze", f"|- ( ( G e. Mnd /\\ X e. B ) -> "
     f"( X .+ {Z0} ) = X )"),
    ("bl2", "syl2anc", "bg bx bl2i"),
    ("bl", "eqtrd", "bl1 bl2"),
    ("br1", "oveq1d", "b0z", f"|- ( {PS} -> ( ( 0 .x. Z ) .+ X ) = "
     f"( {Z0} .+ X ) )"),
    ("br2i", "mndlid", "b p ze", f"|- ( ( G e. Mnd /\\ X e. B ) -> "
     f"( {Z0} .+ X ) = X )"),
    ("br2", "syl2anc", "bg bx br2i"),
    ("br", "eqtrd", "br1 br2"),
    ("base", "eqtr4d", "bl br"),
]

semistep = [
    ("sp", "simpll", "", f"|- ( {CS} -> {PS} )"),
    ("sg", "syl", "sp bg"),
    ("sx", "syl", "sp bx"),
    ("sy", "syl", "sp by"),
    ("sz", "syl", "sp bz"),
    ("sh0", "simp3", "", f"|- ( {PS} -> ( X .+ Y ) = ( Z .+ X ) )"),
    ("sh", "syl", "sp sh0"),
    ("sn", "simplr", "", f"|- ( {CS} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CS} -> {TH} )"),
    ("cyi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Y e. B ) "
     f"-> {YY} e. B )"),
    ("cy", "syl3anc", "sg sn sy cyi"),
    ("czi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Z e. B ) "
     f"-> {YZ} e. B )"),
    ("cz", "syl3anc", "sg sn sz czi"),
    ("e1i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Y e. B "
     f") -> {Y1Y} = {add(YY, 'Y')} )"),
    ("e1a", "syl3anc", "sg sn sy e1i"),
    ("e1", "oveq2d", "e1a", f"|- ( {CS} -> {add('X', Y1Y)} = "
     f"{add('X', add(YY, 'Y'))} )"),
    ("e2i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ {YY} e. B "
     f"/\\ Y e. B ) ) -> {add(add('X', YY), 'Y')} = "
     f"{add('X', add(YY, 'Y'))} )"),
    ("e2", "syl13anc", "sg sx cy sy e2i"),
    ("e3", "oveq1d", "st", f"|- ( {CS} -> {add(add('X', YY), 'Y')} = "
     f"{add(add(YZ, 'X'), 'Y')} )"),
    ("e4i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YZ} e. B /\\ X e. B "
     f"/\\ Y e. B ) ) -> {add(add(YZ, 'X'), 'Y')} = "
     f"{add(YZ, add('X', 'Y'))} )"),
    ("e4", "syl13anc", "sg cz sx sy e4i"),
    ("e5", "oveq2d", "sh", f"|- ( {CS} -> {add(YZ, add('X', 'Y'))} = "
     f"{add(YZ, add('Z', 'X'))} )"),
    ("e6i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YZ} e. B /\\ Z e. B "
     f"/\\ X e. B ) ) -> {add(add(YZ, 'Z'), 'X')} = "
     f"{add(YZ, add('Z', 'X'))} )"),
    ("e6", "syl13anc", "sg cz sz sx e6i"),
    ("e7i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Z e. B "
     f") -> {Y1Z} = {add(YZ, 'Z')} )"),
    ("e7a", "syl3anc", "sg sn sz e7i"),
    ("e7", "oveq1d", "e7a", f"|- ( {CS} -> {add(Y1Z, 'X')} = "
     f"{add(add(YZ, 'Z'), 'X')} )"),
    ("c1", "eqtr4d", "e1 e2"),
    ("c2", "eqtrd", "c1 e3"),
    ("c3", "eqtrd", "c2 e4"),
    ("c4", "eqtrd", "c3 e5"),
    ("c5", "eqtr4d", "c4 e6"),
    ("step", "eqtr4d", "c5 e7"),
]

mndmulgsemiconj = thm(
    "mndmulgsemiconj", "SemiconjBy.pow__right", SEMI,
    "If ` X ` semiconjugates ` Y ` to ` Z ` in a monoid, then it "
    "semiconjugates every multiple of ` Y ` to the same multiple of ` Z ` .  "
    "The proof is by induction, see ~ nn0indd .",
    "btp", AS, f"{render(SL, 'N')} = {render(SR, 'N')}",
    induct(PS, SL, SR, semibase, semistep) + [
        ("ag", "simpl1", "", f"|- ( {AS} -> G e. Mnd )"),
        ("an", "simpl2", "", f"|- ( {AS} -> N e. NN0 )"),
        ("ab", "simpl3", "", f"|- ( {AS} -> ( X e. B /\\ Y e. B /\\ "
         "Z e. B ) )"),
        ("ah", "simpr", "", f"|- ( {AS} -> ( X .+ Y ) = ( Z .+ X ) )"),
        ("ap", "3jca", "ag ab ah", f"|- ( {AS} -> {PS} )"),
        ("qed", "syl2anc", "ap an ind"),
    ],
    dvs("B", "G", "N", "X", "Y", "Z", ".+", ".x."),
)

MA = "( G e. Mnd /\\ ( N e. NN0 /\\ X e. B /\\ Y e. B ) )"
MAS = [
    ("g", "simpl", "", f"|- ( {MA} -> G e. Mnd )"),
    ("n", "simpr1", "", f"|- ( {MA} -> N e. NN0 )"),
    ("x", "simpr2", "", f"|- ( {MA} -> X e. B )"),
    ("y", "simpr3", "", f"|- ( {MA} -> Y e. B )"),
]
XY, YX = add("X", "Y"), add("Y", "X")

mndmulgaddmul = thm(
    "mndmulgaddmul", "mul__pow__mul", GMON,
    "A monoid multiple of a sum, followed by the first term, equals the "
    "first term followed by the multiple of the reversed sum.  Compare "
    "~ mulgaddmul .",
    "btp", MA, f"{add(mul('N', XY), 'X')} = {add('X', mul('N', YX))}",
    MAS + [
        ("xyi", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ X e. B /\\ Y e. B ) "
         f"-> {XY} e. B )"),
        ("xy", "syl3anc", "g x y xyi"),
        ("yxi", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ Y e. B /\\ X e. B ) "
         f"-> {YX} e. B )"),
        ("yx", "syl3anc", "g y x yxi"),
        ("asi", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ Y e. B "
         f"/\\ X e. B ) ) -> {add(XY, 'X')} = {add('X', YX)} )"),
        ("as", "syl13anc", "g x y x asi"),
        ("h", "eqcomd", "as"),
        ("bs", "3jca", "x yx xy", f"|- ( {MA} -> ( X e. B /\\ {YX} e. B /\\ "
         f"{XY} e. B ) )"),
        ("si", "mndmulgsemiconj", "b t p", f"|- ( ( ( G e. Mnd /\\ N e. NN0 "
         f"/\\ ( X e. B /\\ {YX} e. B /\\ {XY} e. B ) ) /\\ "
         f"{add('X', YX)} = {add(XY, 'X')} ) -> "
         f"{add('X', mul('N', YX))} = {add(mul('N', XY), 'X')} )"),
        ("s", "syl31anc", "g n bs h si"),
        ("qed", "eqcomd", "s"),
    ],
)

MC = f"( G e. Mnd /\\ ( N e. NN0 /\\ X e. B /\\ Y e. B ) /\\ {XY} = {YX} )"
MCS = [
    ("g", "simp1", "", f"|- ( {MC} -> G e. Mnd )"),
    ("n", "simp21", "", f"|- ( {MC} -> N e. NN0 )"),
    ("x", "simp22", "", f"|- ( {MC} -> X e. B )"),
    ("y", "simp23", "", f"|- ( {MC} -> Y e. B )"),
    ("h", "simp3", "", f"|- ( {MC} -> {XY} = {YX} )"),
]
NX, NY = mul("N", "X"), mul("N", "Y")

mndmulgcomr = thm(
    "mndmulgcomr", "Commute.pow__right", COMM,
    "If two elements of a monoid commute, the first commutes with every "
    "multiple of the second.  Compare ~ mndmulgaddcom .",
    "btp", MC, f"{add('X', NY)} = {add(NY, 'X')}",
    MCS + [
        ("bs", "3jca", "x y y", f"|- ( {MC} -> ( X e. B /\\ Y e. B /\\ "
         "Y e. B ) )"),
        ("si", "mndmulgsemiconj", "b t p", f"|- ( ( ( G e. Mnd /\\ N e. NN0 "
         f"/\\ ( X e. B /\\ Y e. B /\\ Y e. B ) ) /\\ {XY} = {YX} ) -> "
         f"{add('X', NY)} = {add(NY, 'X')} )"),
        ("qed", "syl31anc", "g n bs h si"),
    ],
)

MD = f"( G e. Mnd /\\ ( N e. NN0 /\\ Y e. B /\\ X e. B ) /\\ {YX} = {XY} )"

mndmulgcoml = thm(
    "mndmulgcoml", "Commute.pow__left", COMM,
    "If two elements of a monoid commute, every multiple of the first "
    "commutes with the second.  Compare ~ mndmulgcomr .",
    "btp", MC, f"{add(NX, 'Y')} = {add('Y', NX)}",
    MCS + [
        ("hc", "eqcomd", "h"),
        ("ci", "mndmulgcomr", "b t p", f"|- ( {MD} -> {add('Y', NX)} = "
         f"{add(NX, 'Y')} )"),
        ("c", "syl131anc", "g n y x hc ci"),
        ("qed", "eqcomd", "c"),
    ],
)

ME = (f"( ( G e. Mnd /\\ ( M e. NN0 /\\ N e. NN0 ) /\\ ( X e. B /\\ "
      f"Y e. B ) ) /\\ {XY} = {YX} )")
MX = mul("M", "X")

mndmulgcom2 = thm(
    "mndmulgcom2", "Commute.pow__pow", COMM,
    "If two elements of a monoid commute, so do any multiples of them.  "
    "Compare ~ mndmulgcom .",
    "btp", ME, f"{add(MX, NY)} = {add(NY, MX)}",
    [
        ("g", "simpl1", "", f"|- ( {ME} -> G e. Mnd )"),
        ("m", "simpl2l", "", f"|- ( {ME} -> M e. NN0 )"),
        ("n", "simpl2r", "", f"|- ( {ME} -> N e. NN0 )"),
        ("x", "simpl3l", "", f"|- ( {ME} -> X e. B )"),
        ("y", "simpl3r", "", f"|- ( {ME} -> Y e. B )"),
        ("h", "simpr", "", f"|- ( {ME} -> {XY} = {YX} )"),
        ("li", "mndmulgcoml", "b t p", f"|- ( ( G e. Mnd /\\ ( M e. NN0 /\\ "
         f"X e. B /\\ Y e. B ) /\\ {XY} = {YX} ) -> {add(MX, 'Y')} = "
         f"{add('Y', MX)} )"),
        ("l", "syl131anc", "g m x y h li"),
        ("ci", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ M e. NN0 /\\ X e. B "
         f") -> {MX} e. B )"),
        ("c", "syl3anc", "g m x ci"),
        ("ri", "mndmulgcomr", "b t p", f"|- ( ( G e. Mnd /\\ ( N e. NN0 /\\ "
         f"{MX} e. B /\\ Y e. B ) /\\ {add(MX, 'Y')} = {add('Y', MX)} ) -> "
         f"{add(MX, NY)} = {add(NY, MX)} )"),
        ("qed", "syl131anc", "g n c y l ri"),
    ],
)

# Commute.mul_pow by induction.
PD = f"( G e. Mnd /\\ ( X e. B /\\ Y e. B ) /\\ {XY} = {YX} )"
DL = ("#", ".x.", ("X", ".+", "Y"))
DR = (("#", ".x.", "X"), ".+", ("#", ".x.", "Y"))
THD = f"{render(DL, 'y')} = {render(DR, 'y')}"
CD = f"( ( {PD} /\\ y e. NN0 ) /\\ {THD} )"
YXX = mul("y", "X")
Y1X = mul("( y + 1 )", "X")

dibase = [
    ("bg", "simp1", "", f"|- ( {PD} -> G e. Mnd )"),
    ("bx", "simp2l", "", f"|- ( {PD} -> X e. B )"),
    ("by", "simp2r", "", f"|- ( {PD} -> Y e. B )"),
    ("ze", "eqid", "", f"|- {Z0} = {Z0}"),
    ("bci", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ X e. B /\\ Y e. B ) "
     f"-> {XY} e. B )"),
    ("bc", "syl3anc", "bg bx by bci"),
    ("b0si", "mulg0", "b ze t", f"|- ( {XY} e. B -> ( 0 .x. {XY} ) = "
     f"{Z0} )"),
    ("b0s", "syl", "bc b0si"),
    ("b0xi", "mulg0", "b ze t", f"|- ( X e. B -> ( 0 .x. X ) = {Z0} )"),
    ("b0x", "syl", "bx b0xi"),
    ("b0yi", "mulg0", "b ze t", f"|- ( Y e. B -> ( 0 .x. Y ) = {Z0} )"),
    ("b0y", "syl", "by b0yi"),
    ("b0o", "oveq12d", "b0x b0y", f"|- ( {PD} -> "
     f"( ( 0 .x. X ) .+ ( 0 .x. Y ) ) = ( {Z0} .+ {Z0} ) )"),
    ("bzi", "mndidcl", "b ze", f"|- ( G e. Mnd -> {Z0} e. B )"),
    ("bz", "syl", "bg bzi"),
    ("bli", "mndlid", "b p ze", f"|- ( ( G e. Mnd /\\ {Z0} e. B ) -> "
     f"( {Z0} .+ {Z0} ) = {Z0} )"),
    ("bl", "syl2anc", "bg bz bli"),
    ("br", "eqtrd", "b0o bl"),
    ("base", "eqtr4d", "b0s br"),
]

distep = [
    ("sp", "simpll", "", f"|- ( {CD} -> {PD} )"),
    ("sg", "syl", "sp bg"),
    ("sx", "syl", "sp bx"),
    ("sy", "syl", "sp by"),
    ("sh0", "simp3", "", f"|- ( {PD} -> {XY} = {YX} )"),
    ("sh", "syl", "sp sh0"),
    ("sn", "simplr", "", f"|- ( {CD} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CD} -> {THD} )"),
    ("sc", "syl", "sp bc"),
    ("cxi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ X e. B ) "
     f"-> {YXX} e. B )"),
    ("cx", "syl3anc", "sg sn sx cxi"),
    ("cyi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Y e. B ) "
     f"-> {YY} e. B )"),
    ("cy", "syl3anc", "sg sn sy cyi"),
    ("ci", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ X e. B /\\ {YY} e. B ) "
     f"-> {add('X', YY)} e. B )"),
    ("cxy", "syl3anc", "sg sx cy ci"),
    ("e1i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ "
     f"{XY} e. B ) -> {mul('( y + 1 )', XY)} = "
     f"{add(mul('y', XY), XY)} )"),
    ("e1", "syl3anc", "sg sn sc e1i"),
    ("e2", "oveq1d", "st", f"|- ( {CD} -> {add(mul('y', XY), XY)} = "
     f"{add(add(YXX, YY), XY)} )"),
    ("e3i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YXX} e. B /\\ "
     f"{YY} e. B /\\ {XY} e. B ) ) -> {add(add(YXX, YY), XY)} = "
     f"{add(YXX, add(YY, XY))} )"),
    ("e3", "syl13anc", "sg cx cy sc e3i"),
    ("e4i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YY} e. B /\\ "
     f"X e. B /\\ Y e. B ) ) -> {add(add(YY, 'X'), 'Y')} = "
     f"{add(YY, XY)} )"),
    ("e4", "syl13anc", "sg cy sx sy e4i"),
    ("e5i", "mndmulgcomr", "b t p", f"|- ( ( G e. Mnd /\\ ( y e. NN0 /\\ "
     f"X e. B /\\ Y e. B ) /\\ {XY} = {YX} ) -> {add('X', YY)} = "
     f"{add(YY, 'X')} )"),
    ("e5", "syl131anc", "sg sn sx sy sh e5i"),
    ("e5o", "oveq1d", "e5", f"|- ( {CD} -> {add(add('X', YY), 'Y')} = "
     f"{add(add(YY, 'X'), 'Y')} )"),
    ("e6i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ "
     f"{YY} e. B /\\ Y e. B ) ) -> {add(add('X', YY), 'Y')} = "
     f"{add('X', add(YY, 'Y'))} )"),
    ("e6", "syl13anc", "sg sx cy sy e6i"),
    ("f1", "eqtrd", "e5o e4"),
    ("f2", "eqtr3d", "f1 e6"),
    ("f3", "oveq2d", "f2", f"|- ( {CD} -> {add(YXX, add(YY, XY))} = "
     f"{add(YXX, add('X', add(YY, 'Y')))} )"),
    ("cyyi", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ {YY} e. B /\\ Y e. B ) "
     f"-> {add(YY, 'Y')} e. B )"),
    ("cyy", "syl3anc", "sg cy sy cyyi"),
    ("e7i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YXX} e. B /\\ "
     f"X e. B /\\ {add(YY, 'Y')} e. B ) ) -> "
     f"{add(add(YXX, 'X'), add(YY, 'Y'))} = "
     f"{add(YXX, add('X', add(YY, 'Y')))} )"),
    ("e7", "syl13anc", "sg cx sx cyy e7i"),
    ("e8i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ X e. B "
     f") -> {Y1X} = {add(YXX, 'X')} )"),
    ("e8", "syl3anc", "sg sn sx e8i"),
    ("e9i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Y e. B "
     f") -> {Y1Y} = {add(YY, 'Y')} )"),
    ("e9", "syl3anc", "sg sn sy e9i"),
    ("e10", "oveq12d", "e8 e9", f"|- ( {CD} -> {add(Y1X, Y1Y)} = "
     f"{add(add(YXX, 'X'), add(YY, 'Y'))} )"),
    ("c1", "3eqtrd", "e1 e2 e3"),
    ("c2", "eqtrd", "c1 f3"),
    ("c3", "eqtr4d", "c2 e7"),
    ("step", "eqtr4d", "c3 e10"),
]

mndmulgdi = thm(
    "mndmulgdi", "Commute.mul__pow", COMM,
    "A monoid multiple of a sum of two commuting elements is the sum of the "
    "multiples.  Compare ~ mulgnn0di , which needs a commutative monoid.  "
    "The proof is by induction, see ~ nn0indd .",
    "btp", MC, f"{mul('N', XY)} = {add(NX, NY)}",
    induct(PD, DL, DR, dibase, distep) + MCS + [
        ("xy", "jca", "x y", f"|- ( {MC} -> ( X e. B /\\ Y e. B ) )"),
        ("ap", "3jca", "g xy h", f"|- ( {MC} -> {PD} )"),
        ("qed", "syl2anc", "ap n ind"),
    ],
    dvs("B", "G", "N", "X", "Y", ".+", ".x."),
)

# pow_mul_pow_eq_one by induction.
PZ = "( G e. Mnd /\\ ( X e. B /\\ Y e. B ) /\\ ( X .+ Y ) = .0. )"
MZ = "( G e. Mnd /\\ ( N e. NN0 /\\ X e. B /\\ Y e. B ) /\\ ( X .+ Y ) = .0. )"
ZL = (("#", ".x.", "X"), ".+", ("#", ".x.", "Y"))
THZ = f"{render(ZL, 'y')} = .0."
CZ = f"( ( {PZ} /\\ y e. NN0 ) /\\ {THZ} )"

zbase = [
    ("bg", "simp1", "", f"|- ( {PZ} -> G e. Mnd )"),
    ("bx", "simp2l", "", f"|- ( {PZ} -> X e. B )"),
    ("by", "simp2r", "", f"|- ( {PZ} -> Y e. B )"),
    ("b0xi", "mulg0", "b o t", "|- ( X e. B -> ( 0 .x. X ) = .0. )"),
    ("b0x", "syl", "bx b0xi"),
    ("b0yi", "mulg0", "b o t", "|- ( Y e. B -> ( 0 .x. Y ) = .0. )"),
    ("b0y", "syl", "by b0yi"),
    ("b0o", "oveq12d", "b0x b0y", f"|- ( {PZ} -> "
     "( ( 0 .x. X ) .+ ( 0 .x. Y ) ) = ( .0. .+ .0. ) )"),
    ("bzi", "mndidcl", "b o", "|- ( G e. Mnd -> .0. e. B )"),
    ("bz", "syl", "bg bzi"),
    ("bli", "mndlid", "b p o", "|- ( ( G e. Mnd /\\ .0. e. B ) -> "
     "( .0. .+ .0. ) = .0. )"),
    ("bl", "syl2anc", "bg bz bli"),
    ("base", "eqtrd", "b0o bl"),
]

zstep = [
    ("sp", "simpll", "", f"|- ( {CZ} -> {PZ} )"),
    ("sg", "syl", "sp bg"),
    ("sx", "syl", "sp bx"),
    ("sy", "syl", "sp by"),
    ("sh0", "simp3", "", f"|- ( {PZ} -> ( X .+ Y ) = .0. )"),
    ("sh", "syl", "sp sh0"),
    ("sn", "simplr", "", f"|- ( {CZ} -> y e. NN0 )"),
    ("st", "simpr", "", f"|- ( {CZ} -> {THZ} )"),
    ("cxi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ X e. B ) "
     f"-> {YXX} e. B )"),
    ("cx", "syl3anc", "sg sn sx cxi"),
    ("cyi", "mulgnn0cl", "b t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ Y e. B ) "
     f"-> {YY} e. B )"),
    ("cy", "syl3anc", "sg sn sy cyi"),
    ("ci", "mndcl", "b p", f"|- ( ( G e. Mnd /\\ Y e. B /\\ {YY} e. B ) "
     f"-> {add('Y', YY)} e. B )"),
    ("cyy", "syl3anc", "sg sy cy ci"),
    ("e1i", "mulgnn0p1", "b t p", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ X e. B "
     f") -> {Y1X} = {add(YXX, 'X')} )"),
    ("e1", "syl3anc", "sg sn sx e1i"),
    ("e2i", "mndmulgp1l", "b p t", f"|- ( ( G e. Mnd /\\ y e. NN0 /\\ "
     f"Y e. B ) -> {Y1Y} = {add('Y', YY)} )"),
    ("e2", "syl3anc", "sg sn sy e2i"),
    ("e3", "oveq12d", "e1 e2", f"|- ( {CZ} -> {add(Y1X, Y1Y)} = "
     f"{add(add(YXX, 'X'), add('Y', YY))} )"),
    ("e4i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( {YXX} e. B /\\ "
     f"X e. B /\\ {add('Y', YY)} e. B ) ) -> "
     f"{add(add(YXX, 'X'), add('Y', YY))} = "
     f"{add(YXX, add('X', add('Y', YY)))} )"),
    ("e4", "syl13anc", "sg cx sx cyy e4i"),
    ("e5i", "mndass", "b p", f"|- ( ( G e. Mnd /\\ ( X e. B /\\ "
     f"Y e. B /\\ {YY} e. B ) ) -> {add(XY, YY)} = "
     f"{add('X', add('Y', YY))} )"),
    ("e5", "syl13anc", "sg sx sy cy e5i"),
    ("e6", "oveq1d", "sh", f"|- ( {CZ} -> {add(XY, YY)} = "
     f"{add('.0.', YY)} )"),
    ("e7i", "mndlid", "b p o", f"|- ( ( G e. Mnd /\\ {YY} e. B ) -> "
     f"{add('.0.', YY)} = {YY} )"),
    ("e7", "syl2anc", "sg cy e7i"),
    ("f1", "eqtr3d", "e5 e6"),
    ("f2", "eqtrd", "f1 e7"),
    ("f3", "oveq2d", "f2", f"|- ( {CZ} -> "
     f"{add(YXX, add('X', add('Y', YY)))} = {add(YXX, YY)} )"),
    ("c1", "3eqtrd", "e3 e4 f3"),
    ("step", "eqtrd", "c1 st"),
]

mndmulgaddeq0 = thm(
    "mndmulgaddeq0", "pow__mul__pow__eq__one", GBASIC,
    "If the sum of two elements of a monoid is the identity, so is the sum "
    "of their multiples by the same nonnegative integer.  The proof is by "
    "induction, see ~ nn0indd .",
    "bpto", MZ, f"{add(NX, NY)} = .0.",
    induct(PZ, ZL, ".0.", zbase, zstep) + [
        ("g", "simp1", "", f"|- ( {MZ} -> G e. Mnd )"),
        ("n", "simp21", "", f"|- ( {MZ} -> N e. NN0 )"),
        ("x", "simp22", "", f"|- ( {MZ} -> X e. B )"),
        ("y", "simp23", "", f"|- ( {MZ} -> Y e. B )"),
        ("h", "simp3", "", f"|- ( {MZ} -> ( X .+ Y ) = .0. )"),
        ("xy", "jca", "x y", f"|- ( {MZ} -> ( X e. B /\\ Y e. B ) )"),
        ("ap", "3jca", "g xy h", f"|- ( {MZ} -> {PZ} )"),
        ("qed", "syl2anc", "ap n ind"),
    ],
    dvs("B", "G", "N", "X", "Y", ".+", ".x.", ".0."),
)

ALL = [
    mulginvsub, mulgabseq0, mndmulgmodid, mndmulgsemiconj, mndmulgaddmul,
    mndmulgcomr, mndmulgcoml, mndmulgcom2, mndmulgdi, mndmulgaddeq0,
]
