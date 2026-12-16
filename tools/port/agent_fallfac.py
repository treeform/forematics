"""Rising and falling factorials: splitting the length, shifting the base,
and when a falling factorial vanishes.  The two splitting laws are proved by
induction with ` nn0indd ` ."""
AUTHOR = "opus"
FB = "Mathlib.Data.Nat.Factorial.Basic"


def thm(label, lean, text, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=FB, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        out["dvlines"] = dv
    return out


def ad(name, src, ctx, body):
    """Weakens ` ( A -> body ) ` to ` ( ctx -> body ) ` with ` adantr ` ."""
    return (name, "adantr", src, f"|- ( {ctx} -> {body} )")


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
    return eqsteps(tag + "a", lhs, v) + eqsteps(tag + "b", rhs, v) + [
        (tag, "eqeq12d", f"{tag}a {tag}b")]


def induct(lhs, rhs, base, step):
    """Steps of an induction on ` NN0 ` with ` nn0indd ` , ending in ` ind ` ."""
    return (
        subst("h0", lhs, rhs, "0") + subst("hy", lhs, rhs, "y")
        + subst("h1", lhs, rhs, "( y + 1 )") + subst("hn", lhs, rhs, "N")
        + base + step
        + [("ind", "nn0indd", "h0 hy h1 hn base step")]
    )


def dvs(*names):
    """Distinct variable lines for the induction variables ` x ` and ` y ` ."""
    return [f"$d x y {n} $." for n in names]


PH = "( A e. CC /\\ M e. NN0 )"
AN = "( A e. CC /\\ M e. NN0 /\\ N e. NN0 )"


def addlaw(label, lean, text, op, sign, p1d, cl, zero, assoc, shcl):
    """Splitting law ` ( A op M ) x. ( ( A sign M ) op N ) = A op ( M + N ) ` ."""
    am = f"( A {sign} M )"
    r = f"( A {op} M )"
    lhs = (r, "x.", (am, op, "#"))
    rhs = ("A", op, ("M", "+", "#"))
    cs = f"( ( {PH} /\\ y e. NN0 ) /\\ {render(lhs, 'y')} = {render(rhs, 'y')} )"
    ry = f"( {am} {op} y )"
    amy = f"( {am} {sign} y )"
    rmy = f"( A {op} ( M + y ) )"
    base = [
        ("ba", "simpl", "", f"|- ( {PH} -> A e. CC )"),
        ("bm", "simpr", "", f"|- ( {PH} -> M e. NN0 )"),
        ("bmc", "nn0cnd", "bm"),
        ("bam", shcl, "ba bmc"),
        ("b0i", zero, "", f"|- ( {am} e. CC -> ( {am} {op} 0 ) = 1 )"),
        ("b0", "syl", "bam b0i"),
        ("b1", "oveq2d", "b0", f"|- ( {PH} -> ( {r} x. ( {am} {op} 0 ) ) = "
         f"( {r} x. 1 ) )"),
        ("rc", cl, "", f"|- ( {PH} -> {r} e. CC )"),
        ("b2", "mulridd", "rc"),
        ("b3", "addridd", "bmc"),
        ("b4", "oveq2d", "b3", f"|- ( {PH} -> ( A {op} ( M + 0 ) ) = {r} )"),
        ("bl", "eqtrd", "b1 b2"),
        ("base", "eqtr4d", "bl b4"),
    ]
    step = [
        ("sp", "simpll", "", f"|- ( {cs} -> {PH} )"),
        ("sa", "syl", "sp ba"),
        ("sm", "syl", "sp bm"),
        ("smc", "nn0cnd", "sm"),
        ("sy", "simplr", "", f"|- ( {cs} -> y e. NN0 )"),
        ("syc", "nn0cnd", "sy"),
        ("st", "simpr", "", f"|- ( {cs} -> {render(lhs, 'y')} = "
         f"{render(rhs, 'y')} )"),
        ("sam", shcl, "sa smc"),
        ("e1", p1d, "sam sy"),
        ("e2", "oveq2d", "e1", f"|- ( {cs} -> ( {r} x. ( {am} {op} "
         f"( y + 1 ) ) ) = ( {r} x. ( {ry} x. {amy} ) ) )"),
        ("src", "syl", "sp rc"),
        ("ryi", cl, "", f"|- ( ( {am} e. CC /\\ y e. NN0 ) -> {ry} e. CC )"),
        ("ryc", "syl2anc", "sam sy ryi"),
        ("amyc", shcl, "sam syc"),
        ("e3", "mulassd", "src ryc amyc"),
        ("e4", "oveq1d", "st", f"|- ( {cs} -> ( ( {r} x. {ry} ) x. {amy} ) "
         f"= ( {rmy} x. {amy} ) )"),
        ("e5", assoc, "sa smc syc"),
        ("e6", "oveq2d", "e5", f"|- ( {cs} -> ( {rmy} x. {amy} ) = "
         f"( {rmy} x. ( A {sign} ( M + y ) ) ) )"),
        ("smy", "nn0addcld", "sm sy"),
        ("e7", p1d, "sa smy"),
        ("soc", "1cnd", "", f"|- ( {cs} -> 1 e. CC )"),
        ("e8", "addassd", "smc syc soc"),
        ("e9", "oveq2d", "e8", f"|- ( {cs} -> ( A {op} ( ( M + y ) + 1 ) ) "
         f"= ( A {op} ( M + ( y + 1 ) ) ) )"),
        ("c2", "eqtr4d", "e2 e3"),
        ("c3", "eqtrd", "c2 e4"),
        ("c4", "eqtrd", "c3 e6"),
        ("c5", "eqtr4d", "c4 e7"),
        ("step", "eqtrd", "c5 e9"),
    ]
    return thm(
        label, lean, text, AN, f"{render(lhs, 'N')} = {render(rhs, 'N')}",
        induct(lhs, rhs, base, step) + [
            ("fa", "simp1", "", f"|- ( {AN} -> A e. CC )"),
            ("fm", "simp2", "", f"|- ( {AN} -> M e. NN0 )"),
            ("fn", "simp3", "", f"|- ( {AN} -> N e. NN0 )"),
            ("fp", "jca", "fa fm"),
            ("qed", "syl2anc", "fp fn ind"),
        ],
        dvs("A", "M", "N"),
    )


risefacadd = addlaw(
    "risefacadd", "ascFactorial__mul__ascFactorial",
    "A rising factorial splits into two along its length.  The proof is by "
    "induction, see ~ nn0indd .  Compare ~ risefacp1 .",
    "RiseFac", "+", "risefacp1d", "risefaccl", "risefac0", "addassd",
    "addcld",
)

fallfacadd = addlaw(
    "fallfacadd", None,
    "A falling factorial splits into two along its length.  This is the "
    "general form behind Mathlib's \"descFactorial__mul__descFactorial\".  "
    "The proof is by induction, see ~ nn0indd .  "
    "Compare ~ risefacadd .",
    "FallFac", "-", "fallfacp1d", "fallfaccl", "fallfac0", "subsub4d",
    "subcld",
)

AK = "( A e. CC /\\ K e. ( 0 ... M ) )"

fallfacmulsub = thm(
    "fallfacmulsub", "descFactorial__mul__descFactorial",
    "A falling factorial of length ` M ` is one of length ` K ` times one "
    "of length ` M - K ` that starts ` K ` lower.  Compare ~ fallfacadd .",
    AK, "( ( ( A - K ) FallFac ( M - K ) ) x. ( A FallFac K ) ) = "
    "( A FallFac M )",
    [
        ("a", "simpl", "", f"|- ( {AK} -> A e. CC )"),
        ("f", "simpr", "", f"|- ( {AK} -> K e. ( 0 ... M ) )"),
        ("ki", "elfznn0", "", "|- ( K e. ( 0 ... M ) -> K e. NN0 )"),
        ("k", "syl", "f ki"),
        ("mki", "fznn0sub", "", "|- ( K e. ( 0 ... M ) -> ( M - K ) e. NN0 )"),
        ("mk", "syl", "f mki"),
        ("mi", "elfz3nn0", "", "|- ( K e. ( 0 ... M ) -> M e. NN0 )"),
        ("m", "syl", "f mi"),
        ("i", "fallfacadd", "", "|- ( ( A e. CC /\\ K e. NN0 /\\ ( M - K ) "
         "e. NN0 ) -> ( ( A FallFac K ) x. ( ( A - K ) FallFac ( M - K ) ) ) "
         "= ( A FallFac ( K + ( M - K ) ) ) )"),
        ("j", "syl3anc", "a k mk i"),
        ("kc", "nn0cnd", "k"),
        ("mc", "nn0cnd", "m"),
        ("e", "pncan3d", "kc mc"),
        ("e2", "oveq2d", "e", f"|- ( {AK} -> ( A FallFac ( K + ( M - K ) ) )"
         " = ( A FallFac M ) )"),
        ("j2", "eqtrd", "j e2"),
        ("c1i", "fallfaccl", "", "|- ( ( A e. CC /\\ K e. NN0 ) -> "
         "( A FallFac K ) e. CC )"),
        ("c1", "syl2anc", "a k c1i"),
        ("akc", "subcld", "a kc"),
        ("c2i", "fallfaccl", "", "|- ( ( ( A - K ) e. CC /\\ ( M - K ) e. NN0 "
         ") -> ( ( A - K ) FallFac ( M - K ) ) e. CC )"),
        ("c2", "syl2anc", "akc mk c2i"),
        ("x", "mulcomd", "c2 c1"),
        ("qed", "eqtrd", "x j2"),
    ],
)

NK = "( N e. NN0 /\\ K e. NN0 )"

facrisefac = thm(
    "facrisefac", "factorial__mul__ascFactorial",
    "The factorial of ` N + K ` is the factorial of ` N ` times a rising "
    "factorial.  Compare ~ risefacfac and ~ risefacadd .",
    NK, "( ( ! ` N ) x. ( ( N + 1 ) RiseFac K ) ) = ( ! ` ( N + K ) )",
    [
        ("n", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {NK} -> K e. NN0 )"),
        ("o", "1cnd", "", f"|- ( {NK} -> 1 e. CC )"),
        ("i", "risefacadd", "", "|- ( ( 1 e. CC /\\ N e. NN0 /\\ K e. NN0 ) -> "
         "( ( 1 RiseFac N ) x. ( ( 1 + N ) RiseFac K ) ) = "
         "( 1 RiseFac ( N + K ) ) )"),
        ("j", "syl3anc", "o n k i"),
        ("r1i", "risefacfac", "", "|- ( N e. NN0 -> ( 1 RiseFac N ) = "
         "( ! ` N ) )"),
        ("r1", "syl", "n r1i"),
        ("nk", "nn0addcld", "n k"),
        ("r2i", "risefacfac", "", "|- ( ( N + K ) e. NN0 -> "
         "( 1 RiseFac ( N + K ) ) = ( ! ` ( N + K ) ) )"),
        ("r2", "syl", "nk r2i"),
        ("nc", "nn0cnd", "n"),
        ("c", "addcomd", "o nc"),
        ("c2", "oveq1d", "c", f"|- ( {NK} -> ( ( 1 + N ) RiseFac K ) = "
         "( ( N + 1 ) RiseFac K ) )"),
        ("c3", "oveq12d", "r1 c2", f"|- ( {NK} -> ( ( 1 RiseFac N ) x. "
         "( ( 1 + N ) RiseFac K ) ) = ( ( ! ` N ) x. ( ( N + 1 ) RiseFac K ) "
         ") )"),
        ("qed", "3eqtr3d", "j c3 r2"),
    ],
)

AC = "( A e. CC /\\ N e. NN0 )"

risefacp1mul = thm(
    "risefacp1mul", "succ__ascFactorial",
    "Shifting the base of a rising factorial by 1.  Compare ~ risefacp1 "
    "and ~ risefacadd .",
    AC, "( A x. ( ( A + 1 ) RiseFac N ) ) = ( ( A + N ) x. ( A RiseFac N ) )",
    [
        ("a", "simpl", "", f"|- ( {AC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {AC} -> N e. NN0 )"),
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", f"|- ( {AC} -> 1 e. NN0 )"),
        ("i", "risefacadd", "", "|- ( ( A e. CC /\\ 1 e. NN0 /\\ N e. NN0 ) -> "
         "( ( A RiseFac 1 ) x. ( ( A + 1 ) RiseFac N ) ) = "
         "( A RiseFac ( 1 + N ) ) )"),
        ("j", "syl3anc", "a o n i"),
        ("r1i", "risefac1", "", "|- ( A e. CC -> ( A RiseFac 1 ) = A )"),
        ("r1", "syl", "a r1i"),
        ("c1", "oveq1d", "r1", f"|- ( {AC} -> ( ( A RiseFac 1 ) x. "
         "( ( A + 1 ) RiseFac N ) ) = ( A x. ( ( A + 1 ) RiseFac N ) ) )"),
        ("oc", "1cnd", "", f"|- ( {AC} -> 1 e. CC )"),
        ("nc", "nn0cnd", "n"),
        ("c2", "addcomd", "oc nc"),
        ("c3", "oveq2d", "c2", f"|- ( {AC} -> ( A RiseFac ( 1 + N ) ) = "
         "( A RiseFac ( N + 1 ) ) )"),
        ("p", "risefacp1d", "a n"),
        ("rci", "risefaccl", "", f"|- ( {AC} -> ( A RiseFac N ) e. CC )"),
        ("anc", "addcld", "a nc"),
        ("m", "mulcomd", "rci anc"),
        ("x1", "eqtr3d", "c1 j"),
        ("x2", "eqtrd", "x1 c3"),
        ("x3", "eqtrd", "x2 p"),
        ("qed", "eqtrd", "x3 m"),
    ],
)

A1 = "( A + 1 )"

fallfacp1p1 = thm(
    "fallfacp1p1", "succ__descFactorial__succ",
    "Raising both the base and the length of a falling factorial by 1.  "
    "Compare ~ fallfacp1 and ~ fallfacadd .",
    AC, f"( {A1} FallFac ( N + 1 ) ) = ( {A1} x. ( A FallFac N ) )",
    [
        ("a", "simpl", "", f"|- ( {AC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {AC} -> N e. NN0 )"),
        ("oc", "1cnd", "", f"|- ( {AC} -> 1 e. CC )"),
        ("a1", "addcld", "a oc"),
        ("o0", "1nn0", ""),
        ("o", "a1i", "o0", f"|- ( {AC} -> 1 e. NN0 )"),
        ("i", "fallfacadd", "", f"|- ( ( {A1} e. CC /\\ 1 e. NN0 /\\ N e. NN0 "
         f") -> ( ( {A1} FallFac 1 ) x. ( ( {A1} - 1 ) FallFac N ) ) = "
         f"( {A1} FallFac ( 1 + N ) ) )"),
        ("j", "syl3anc", "a1 o n i"),
        ("r1i", "fallfac1", "", f"|- ( {A1} e. CC -> ( {A1} FallFac 1 ) = "
         f"{A1} )"),
        ("r1", "syl", "a1 r1i"),
        ("r2", "pncand", "a oc"),
        ("r3", "oveq1d", "r2", f"|- ( {AC} -> ( ( {A1} - 1 ) FallFac N ) = "
         "( A FallFac N ) )"),
        ("r4", "oveq12d", "r1 r3", f"|- ( {AC} -> ( ( {A1} FallFac 1 ) x. "
         f"( ( {A1} - 1 ) FallFac N ) ) = ( {A1} x. ( A FallFac N ) ) )"),
        ("nc", "nn0cnd", "n"),
        ("c2", "addcomd", "oc nc"),
        ("c3", "oveq2d", "c2", f"|- ( {AC} -> ( {A1} FallFac ( 1 + N ) ) = "
         f"( {A1} FallFac ( N + 1 ) ) )"),
        ("qed", "3eqtr3rd", "j r4 c3"),
    ],
)

fallfacp1mul = thm(
    "fallfacp1mul", "succ__descFactorial",
    "Shifting the base of a falling factorial by 1.  Compare ~ fallfacp1p1 "
    "and ~ risefacp1mul .",
    AC, f"( ( {A1} - N ) x. ( {A1} FallFac N ) ) = "
    f"( {A1} x. ( A FallFac N ) )",
    [
        ("a", "simpl", "", f"|- ( {AC} -> A e. CC )"),
        ("n", "simpr", "", f"|- ( {AC} -> N e. NN0 )"),
        ("oc", "1cnd", "", f"|- ( {AC} -> 1 e. CC )"),
        ("a1", "addcld", "a oc"),
        ("p", "fallfacp1d", "a1 n"),
        ("q", "fallfacp1p1", "", f"|- ( {AC} -> ( {A1} FallFac ( N + 1 ) ) = "
         f"( {A1} x. ( A FallFac N ) ) )"),
        ("fci", "fallfaccl", "", f"|- ( ( {A1} e. CC /\\ N e. NN0 ) -> "
         f"( {A1} FallFac N ) e. CC )"),
        ("fc", "syl2anc", "a1 n fci"),
        ("nc", "nn0cnd", "n"),
        ("sc", "subcld", "a1 nc"),
        ("m", "mulcomd", "fc sc"),
        ("x1", "eqtr3d", "p q"),
        ("qed", "eqtr3d", "m x1"),
    ],
)

LE = f"( {NK} /\\ K <_ N )"
LT = f"( {NK} /\\ N < K )"
FF = "( N FallFac K )"

fallfaceq0 = thm(
    "fallfaceq0", "descFactorial__eq__zero__iff__lt",
    "A falling factorial of a nonnegative integer vanishes exactly when its "
    "length exceeds the base.  Compare ~ 0fallfac and ~ fallfacval4 .",
    NK, f"( {FF} = 0 <-> N < K )",
    [
        ("n", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {NK} -> K e. NN0 )"),
        ("nr", "nn0red", "n"),
        ("kr", "nn0red", "k"),
        ad("an", "n", LE, "N e. NN0"),
        ad("ak", "k", LE, "K e. NN0"),
        ("al", "simpr", "", f"|- ( {LE} -> K <_ N )"),
        ("aj", "3jca", "ak an al"),
        ("ef", "elfz2nn0", "", "|- ( K e. ( 0 ... N ) <-> ( K e. NN0 /\\ "
         "N e. NN0 /\\ K <_ N ) )"),
        ("kf", "sylibr", "aj ef"),
        ("v", "fallfacval4", "", f"|- ( K e. ( 0 ... N ) -> {FF} = "
         "( ( ! ` N ) / ( ! ` ( N - K ) ) ) )"),
        ("v1", "syl", "kf v"),
        ("fn", "faccld", "an"),
        ("fnc", "nncnd", "fn"),
        ("fnn", "nnne0d", "fn"),
        ("s", "fznn0sub", "", "|- ( K e. ( 0 ... N ) -> ( N - K ) e. NN0 )"),
        ("s1", "syl", "kf s"),
        ("fs", "faccld", "s1"),
        ("fsc", "nncnd", "fs"),
        ("fsn", "nnne0d", "fs"),
        ("d", "divne0d", "fnc fsc fnn fsn"),
        ("d2", "eqnetrd", "v1 d"),
        ("d3", "ex", "d2"),
        ("l", "lenltd", "kr nr"),
        ("d4", "sylbird", "l d3"),
        ("fwd", "necon4bd", "d4"),
        ("t1", "simpr", "", f"|- ( {LT} -> N < K )"),
        ad("tn", "n", LT, "N e. NN0"),
        ad("tk", "k", LT, "K e. NN0"),
        ("tnz", "nn0zd", "tn"),
        ("tkz", "nn0zd", "tk"),
        ("zi", "znnsub", "", "|- ( ( N e. ZZ /\\ K e. ZZ ) -> ( N < K <-> "
         "( K - N ) e. NN ) )"),
        ("z", "syl2anc", "tnz tkz zi"),
        ("z2", "mpbid", "t1 z"),
        ("z3", "nnnn0d", "z2"),
        ("tnc", "nn0cnd", "tn"),
        ("i", "fallfacadd", "", "|- ( ( N e. CC /\\ N e. NN0 /\\ ( K - N ) "
         "e. NN0 ) -> ( ( N FallFac N ) x. ( ( N - N ) FallFac ( K - N ) ) ) "
         "= ( N FallFac ( N + ( K - N ) ) ) )"),
        ("j", "syl3anc", "tnc tn z3 i"),
        ("e1", "subidd", "tnc"),
        ("e2", "oveq1d", "e1", f"|- ( {LT} -> ( ( N - N ) FallFac ( K - N ) "
         ") = ( 0 FallFac ( K - N ) ) )"),
        ("e3", "0fallfac", "", "|- ( ( K - N ) e. NN -> "
         "( 0 FallFac ( K - N ) ) = 0 )"),
        ("e4", "syl", "z2 e3"),
        ("e5", "eqtrd", "e2 e4"),
        ("e6", "oveq2d", "e5", f"|- ( {LT} -> ( ( N FallFac N ) x. "
         "( ( N - N ) FallFac ( K - N ) ) ) = ( ( N FallFac N ) x. 0 ) )"),
        ("ffi", "fallfaccl", "", "|- ( ( N e. CC /\\ N e. NN0 ) -> "
         "( N FallFac N ) e. CC )"),
        ("ffc", "syl2anc", "tnc tn ffi"),
        ("e7", "mul01d", "ffc"),
        ("e8", "eqtrd", "e6 e7"),
        ("tkc", "nn0cnd", "tk"),
        ("e9", "pncan3d", "tnc tkc"),
        ("e10", "oveq2d", "e9", f"|- ( {LT} -> ( N FallFac ( N + ( K - N ) ) "
         f") = {FF} )"),
        ("e11", "3eqtr3rd", "j e8 e10"),
        ("bwd", "ex", "e11"),
        ("qed", "impbid", "fwd bwd"),
    ],
)

ALL = [risefacadd, fallfacadd, fallfacmulsub, facrisefac, risefacp1mul,
       fallfacp1p1, fallfacp1mul, fallfaceq0]
