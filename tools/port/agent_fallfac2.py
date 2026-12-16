"""Rising factorials as falling factorials, binomial coefficients and
factorial divisors, and two product identities of binomial coefficients.
The first theorem is proved by induction with ` nn0indd ` ."""
AUTHOR = "opus"
FB = "Mathlib.Data.Nat.Factorial.Basic"
CB = "Mathlib.Data.Nat.Choose.Basic"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem."""
    out = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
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
    return eqsteps(tag + "a", lhs, v) + eqsteps(tag + "b", rhs, v) + [
        (tag, "eqeq12d", f"{tag}a {tag}b")]


def induct(lhs, rhs, base, step, n):
    """Steps of an induction on ` NN0 ` with ` nn0indd ` , ending in ` ind ` ."""
    return (
        subst("h0", lhs, rhs, "0") + subst("hy", lhs, rhs, "y")
        + subst("h1", lhs, rhs, "( y + 1 )") + subst("hn", lhs, rhs, n)
        + base + step
        + [("ind", "nn0indd", "h0 hy h1 hn base step")]
    )


def dvs(*names):
    """Distinct variable lines for the induction variables ` x ` and ` y ` ."""
    return [f"$d x y {n} $." for n in names]


LHS = (("A", "+", "#"), "FallFac", "#")
RHS = (("A", "+", "1"), "RiseFac", "#")
CS = (f"( ( A e. CC /\\ y e. NN0 ) /\\ {render(LHS, 'y')} = "
      f"{render(RHS, 'y')} )")
AY = "( A + y )"
AY1 = "( ( A + y ) + 1 )"
R = "( ( A + 1 ) RiseFac y )"

fallfacrisefac = thm(
    "fallfacrisefac", "add__descFactorial__eq__ascFactorial", FB,
    "A rising factorial is a falling factorial of the same length that "
    "starts at its top factor.  The proof is by induction, see ~ nn0indd .  "
    "Compare ~ risefallfac and ~ fallfacp1p1 .",
    "( A e. CC /\\ K e. NN0 )",
    f"{render(LHS, 'K')} = {render(RHS, 'K')}",
    induct(LHS, RHS, [
        ("b0", "id", "", "|- ( A e. CC -> A e. CC )"),
        ("b1", "addridd", "b0"),
        ("b2", "oveq1d", "b1", "|- ( A e. CC -> ( ( A + 0 ) FallFac 0 ) = "
         "( A FallFac 0 ) )"),
        ("b3", "fallfac0", "", "|- ( A e. CC -> ( A FallFac 0 ) = 1 )"),
        ("b4", "eqtrd", "b2 b3"),
        ("bo", "1cnd", "", "|- ( A e. CC -> 1 e. CC )"),
        ("ba", "addcld", "b0 bo"),
        ("b5i", "risefac0", "", "|- ( ( A + 1 ) e. CC -> "
         "( ( A + 1 ) RiseFac 0 ) = 1 )"),
        ("b5", "syl", "ba b5i"),
        ("base", "eqtr4d", "b4 b5"),
    ], [
        ("sa", "simpll", "", f"|- ( {CS} -> A e. CC )"),
        ("sy", "simplr", "", f"|- ( {CS} -> y e. NN0 )"),
        ("syc", "nn0cnd", "sy"),
        ("st", "simpr", "", f"|- ( {CS} -> {render(LHS, 'y')} = "
         f"{render(RHS, 'y')} )"),
        ("say", "addcld", "sa syc"),
        ("e1i", "fallfacp1p1", "", f"|- ( ( {AY} e. CC /\\ y e. NN0 ) -> "
         f"( {AY1} FallFac ( y + 1 ) ) = ( {AY1} x. ( {AY} FallFac y ) ) )"),
        ("e1", "syl2anc", "say sy e1i"),
        ("so", "1cnd", "", f"|- ( {CS} -> 1 e. CC )"),
        ("e0", "addassd", "sa syc so"),
        ("e0b", "oveq1d", "e0", f"|- ( {CS} -> ( {AY1} FallFac ( y + 1 ) ) "
         "= ( ( A + ( y + 1 ) ) FallFac ( y + 1 ) ) )"),
        ("e2", "oveq2d", "st", f"|- ( {CS} -> ( {AY1} x. ( {AY} FallFac y ) "
         f") = ( {AY1} x. {R} ) )"),
        ("sa1", "addcld", "sa so"),
        ("r1", "risefacp1d", "sa1 sy"),
        ("c", "add32d", "sa syc so"),
        ("rci", "risefaccl", "", "|- ( ( ( A + 1 ) e. CC /\\ y e. NN0 ) -> "
         f"{R} e. CC )"),
        ("rc", "syl2anc", "sa1 sy rci"),
        ("ayo", "addcld", "say so"),
        ("m", "mulcomd", "ayo rc"),
        ("c2", "oveq2d", "c", f"|- ( {CS} -> ( {R} x. {AY1} ) = "
         f"( {R} x. ( ( A + 1 ) + y ) ) )"),
        ("x1", "eqtrd", "e1 e2"),
        ("x2", "eqtrd", "x1 m"),
        ("x3", "eqtrd", "x2 c2"),
        ("x4", "eqtr4d", "x3 r1"),
        ("step", "eqtr3d", "e0b x4"),
    ], "K"),
    dvs("A", "K"),
)

NK = "( N e. NN0 /\\ K e. NN0 )"

risefacbc = thm(
    "risefacbc", "ascFactorial__eq__factorial__mul__choose", CB,
    "A rising factorial of a positive integer is a factorial times a "
    "binomial coefficient.  Compare ~ fallfacbc and ~ facrisefac .",
    NK, "( ( N + 1 ) RiseFac K ) = ( ( ! ` K ) x. ( ( N + K ) _C K ) )",
    [
        ("n", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {NK} -> K e. NN0 )"),
        ("nc", "nn0cnd", "n"),
        ("ii", "fallfacrisefac", "", "|- ( ( N e. CC /\\ K e. NN0 ) -> "
         "( ( N + K ) FallFac K ) = ( ( N + 1 ) RiseFac K ) )"),
        ("i", "syl2anc", "nc k ii"),
        ("nk", "nn0addcld", "n k"),
        ("ji", "fallfacbc", "", "|- ( ( ( N + K ) e. NN0 /\\ K e. NN0 ) -> "
         "( ( N + K ) FallFac K ) = ( ( ! ` K ) x. ( ( N + K ) _C K ) ) )"),
        ("j", "syl2anc", "nk k ji"),
        ("qed", "eqtr3d", "i j"),
    ],
)

PN = f"( {NK} /\\ N e. NN )"
PZ = f"( {NK} /\\ N = 0 )"
N1 = "( N - 1 )"
BC1 = f"( ( {N1} + K ) _C K )"
M1 = "( -u 1 ^ K )"

facdvdsrisefac = thm(
    "facdvdsrisefac", "factorial__dvd__ascFactorial", CB,
    "The factorial of ` K ` divides every rising factorial of length ` K ` "
    "of a nonnegative integer.  Compare ~ facdvdsfallfac and ~ risefacbc .",
    NK, "( ! ` K ) || ( N RiseFac K )",
    [
        # Case N e. NN: ~ risefacbc at N - 1 .
        ("p0", "simpr", "", f"|- ( {PN} -> N e. NN )"),
        ("pk", "simplr", "", f"|- ( {PN} -> K e. NN0 )"),
        ("pmi", "nnm1nn0", "", f"|- ( N e. NN -> {N1} e. NN0 )"),
        ("pm", "syl", "p0 pmi"),
        ("p1i", "risefacbc", "", f"|- ( ( {N1} e. NN0 /\\ K e. NN0 ) -> "
         f"( ( {N1} + 1 ) RiseFac K ) = ( ( ! ` K ) x. {BC1} ) )"),
        ("p1", "syl2anc", "pm pk p1i"),
        ("pnc", "nncnd", "p0"),
        ("po", "1cnd", "", f"|- ( {PN} -> 1 e. CC )"),
        ("p2", "npcand", "pnc po"),
        ("p3", "oveq1d", "p2", f"|- ( {PN} -> ( ( {N1} + 1 ) RiseFac K ) = "
         "( N RiseFac K ) )"),
        ("p4", "eqtr3d", "p1 p3"),
        ("pf", "faccld", "pk"),
        ("pfz", "nnzd", "pf"),
        ("pmk", "nn0addcld", "pm pk"),
        ("pkz", "nn0zd", "pk"),
        ("pbi", "bccl", "", f"|- ( ( ( {N1} + K ) e. NN0 /\\ K e. ZZ ) -> "
         f"{BC1} e. NN0 )"),
        ("pb", "syl2anc", "pmk pkz pbi"),
        ("pbz", "nn0zd", "pb"),
        ("p5i", "dvdsmul1", "", f"|- ( ( ( ! ` K ) e. ZZ /\\ {BC1} e. ZZ ) "
         f"-> ( ! ` K ) || ( ( ! ` K ) x. {BC1} ) )"),
        ("p5", "syl2anc", "pfz pbz p5i"),
        ("cn", "breqtrd", "p5 p4"),
        # Case N = 0: ~ risefallfac and ~ facdvdsfallfac at 0 .
        ("z0", "simpr", "", f"|- ( {PZ} -> N = 0 )"),
        ("zk", "simplr", "", f"|- ( {PZ} -> K e. NN0 )"),
        ("z1", "oveq1d", "z0", f"|- ( {PZ} -> ( N RiseFac K ) = "
         "( 0 RiseFac K ) )"),
        ("zc", "0cnd", "", f"|- ( {PZ} -> 0 e. CC )"),
        ("z2i", "risefallfac", "", "|- ( ( 0 e. CC /\\ K e. NN0 ) -> "
         f"( 0 RiseFac K ) = ( {M1} x. ( -u 0 FallFac K ) ) )"),
        ("z2", "syl2anc", "zc zk z2i"),
        ("z3", "neg0", ""),
        ("z4", "oveq1i", "z3", "|- ( -u 0 FallFac K ) = ( 0 FallFac K )"),
        ("z5", "oveq2i", "z4", f"|- ( {M1} x. ( -u 0 FallFac K ) ) = "
         f"( {M1} x. ( 0 FallFac K ) )"),
        ("z6", "eqtrdi", "z2 z5"),
        ("z7", "eqtrd", "z1 z6"),
        ("zn", "0nn0", ""),
        ("zna", "a1i", "zn", f"|- ( {PZ} -> 0 e. NN0 )"),
        ("z8i", "facdvdsfallfac", "", "|- ( ( 0 e. NN0 /\\ K e. NN0 ) -> "
         "( ! ` K ) || ( 0 FallFac K ) )"),
        ("z8", "syl2anc", "zna zk z8i"),
        ("zkz", "nn0zd", "zk"),
        ("zmi", "m1expcl", "", f"|- ( K e. ZZ -> {M1} e. ZZ )"),
        ("zm", "syl", "zkz zmi"),
        ("zz", "0zd", "", f"|- ( {PZ} -> 0 e. ZZ )"),
        ("zfi", "zfallfaccl", "", "|- ( ( 0 e. ZZ /\\ K e. NN0 ) -> "
         "( 0 FallFac K ) e. ZZ )"),
        ("zf", "syl2anc", "zz zk zfi"),
        ("z9i", "dvdsmul2", "", f"|- ( ( {M1} e. ZZ /\\ ( 0 FallFac K ) e. ZZ"
         f" ) -> ( 0 FallFac K ) || ( {M1} x. ( 0 FallFac K ) ) )"),
        ("z9", "syl2anc", "zm zf z9i"),
        ("zg", "faccld", "zk"),
        ("zgz", "nnzd", "zg"),
        ("zmf", "zmulcld", "zm zf"),
        ("z10", "dvdstrd", "zgz zf zmf z8 z9"),
        ("cz", "breqtrrd", "z10 z7"),
        # Join the cases.
        ("j1", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("j2i", "elnn0", "", "|- ( N e. NN0 <-> ( N e. NN \\/ N = 0 ) )"),
        ("j2", "sylib", "j1 j2i"),
        ("qed", "mpjaodan", "cn cz j2"),
    ],
)

FF = "( N FallFac K )"

fallfacgt0 = thm(
    "fallfacgt0", "descFactorial__pos", FB,
    "A falling factorial of a nonnegative integer is positive exactly when "
    "its length is at most the base.  Compare ~ fallfaceq0 .",
    NK, f"( 0 < {FF} <-> K <_ N )",
    [
        ("n", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {NK} -> K e. NN0 )"),
        ("f", "faccld", "k"),
        ("f0", "nnnn0d", "f"),
        ("kz", "nn0zd", "k"),
        ("bi", "bccl", "", "|- ( ( N e. NN0 /\\ K e. ZZ ) -> "
         "( N _C K ) e. NN0 )"),
        ("b", "syl2anc", "n kz bi"),
        ("m", "nn0mulcld", "f0 b"),
        ("e", "fallfacbc", "", f"|- ( {NK} -> {FF} = "
         "( ( ! ` K ) x. ( N _C K ) ) )"),
        ("x", "eqeltrd", "e m"),
        ("b1i", "nn0le0eq0", "", f"|- ( {FF} e. NN0 -> ( {FF} <_ 0 <-> "
         f"{FF} = 0 ) )"),
        ("b1", "syl", "x b1i"),
        ("b2", "fallfaceq0", "", f"|- ( {NK} -> ( {FF} = 0 <-> N < K ) )"),
        ("b3", "bitrd", "b1 b2"),
        ("b4", "notbid", "b3"),
        ("z", "0red", "", f"|- ( {NK} -> 0 e. RR )"),
        ("xr", "nn0red", "x"),
        ("b5", "ltnled", "z xr"),
        ("kr", "nn0red", "k"),
        ("nr", "nn0red", "n"),
        ("b6", "lenltd", "kr nr"),
        ("qed", "3bitr4d", "b4 b5 b6"),
    ],
)

C = "( N _C K )"
N1C = "( ( N + 1 ) _C K )"

bcmulp1 = thm(
    "bcmulp1", "choose__mul__succ__eq", CB,
    "A binomial coefficient times ` N + 1 ` , in terms of the next row.  "
    "Compare ~ bcp1n , which needs ` K <_ N ` and divides.",
    NK, f"( {C} x. ( N + 1 ) ) = ( {N1C} x. ( ( N + 1 ) - K ) )",
    [
        ("n", "simpl", "", f"|- ( {NK} -> N e. NN0 )"),
        ("k", "simpr", "", f"|- ( {NK} -> K e. NN0 )"),
        ("a", "bcp1nkmul", "", f"|- ( {NK} -> ( ( N + 1 ) x. {C} ) = "
         "( ( ( N + 1 ) _C ( K + 1 ) ) x. ( K + 1 ) ) )"),
        ("n1i", "peano2nn0", "", "|- ( N e. NN0 -> ( N + 1 ) e. NN0 )"),
        ("n1", "syl", "n n1i"),
        ("bi", "bcp1kmul", "", "|- ( ( ( N + 1 ) e. NN0 /\\ K e. NN0 ) -> "
         "( ( ( N + 1 ) _C ( K + 1 ) ) x. ( K + 1 ) ) = "
         f"( {N1C} x. ( ( N + 1 ) - K ) ) )"),
        ("b", "syl2anc", "n1 k bi"),
        ("kz", "nn0zd", "k"),
        ("ci", "bccl", "", f"|- ( ( N e. NN0 /\\ K e. ZZ ) -> {C} e. NN0 )"),
        ("c0", "syl2anc", "n kz ci"),
        ("cc", "nn0cnd", "c0"),
        ("n1c", "nn0cnd", "n1"),
        ("m", "mulcomd", "cc n1c"),
        ("qed", "3eqtrd", "m a b"),
    ],
)

SS = "( S e. ( 0 ... K ) /\\ S e. ( 0 ... N ) )"
A_ = "( K _C S )"
B_ = "( ! ` S )"
C_ = "( ! ` ( K - S ) )"
D_ = "( N _C K )"
E_ = "( ( N - S ) _C ( K - S ) )"
F_ = "( N _C S )"
BC = f"( {B_} x. {C_} )"
AD = f"( {A_} x. {D_} )"
EF = f"( {E_} x. {F_} )"
FF1 = "( ( N - S ) FallFac ( K - S ) )"
FF2 = "( N FallFac S )"

bcmul = thm(
    "bcmul", "choose__mul", CB,
    "Choosing ` K ` of ` N ` and then ` S ` of those ` K ` is choosing ` S ` "
    "first and then the other ` K - S ` .  Mathlib needs no ` S <_ N ` , "
    "because its subtraction stops at 0.  Compare ~ bcfacmul and "
    "~ fallfacmulsub .",
    SS, f"( {D_} x. {A_} ) = ( {F_} x. {E_} )",
    [
        ("s1", "simpl", "", f"|- ( {SS} -> S e. ( 0 ... K ) )"),
        ("s2", "simpr", "", f"|- ( {SS} -> S e. ( 0 ... N ) )"),
        ("ki", "elfz3nn0", "", "|- ( S e. ( 0 ... K ) -> K e. NN0 )"),
        ("k", "syl", "s1 ki"),
        ("ni", "elfz3nn0", "", "|- ( S e. ( 0 ... N ) -> N e. NN0 )"),
        ("n", "syl", "s2 ni"),
        ("si", "elfznn0", "", "|- ( S e. ( 0 ... K ) -> S e. NN0 )"),
        ("s", "syl", "s1 si"),
        ("ksi", "fznn0sub", "", "|- ( S e. ( 0 ... K ) -> ( K - S ) e. NN0 )"),
        ("ks", "syl", "s1 ksi"),
        ("nsi", "fznn0sub", "", "|- ( S e. ( 0 ... N ) -> ( N - S ) e. NN0 )"),
        ("ns", "syl", "s2 nsi"),
        ("nc", "nn0cnd", "n"),
        ("sz", "nn0zd", "s"),
        ("kz", "nn0zd", "k"),
        ("ksz", "nn0zd", "ks"),
        # Closure of the six factors.
        ("ai", "bccl", "", f"|- ( ( K e. NN0 /\\ S e. ZZ ) -> {A_} e. NN0 )"),
        ("a0", "syl2anc", "k sz ai"),
        ("a", "nn0cnd", "a0"),
        ("b0", "faccld", "s"),
        ("b", "nncnd", "b0"),
        ("bn", "nnne0d", "b0"),
        ("c0", "faccld", "ks"),
        ("c", "nncnd", "c0"),
        ("cn", "nnne0d", "c0"),
        ("di", "bccl", "", f"|- ( ( N e. NN0 /\\ K e. ZZ ) -> {D_} e. NN0 )"),
        ("d0", "syl2anc", "n kz di"),
        ("d", "nn0cnd", "d0"),
        ("ei", "bccl", "", f"|- ( ( ( N - S ) e. NN0 /\\ ( K - S ) e. ZZ ) "
         f"-> {E_} e. NN0 )"),
        ("e0", "syl2anc", "ns ksz ei"),
        ("e", "nn0cnd", "e0"),
        ("fi", "bccl", "", f"|- ( ( N e. NN0 /\\ S e. ZZ ) -> {F_} e. NN0 )"),
        ("f0", "syl2anc", "n sz fi"),
        ("f", "nn0cnd", "f0"),
        # The falling factorial ( N FallFac K ) two ways.
        ("q1i", "bcfacmul", "", f"|- ( S e. ( 0 ... K ) -> ( ( {A_} x. {B_} "
         f") x. {C_} ) = ( ! ` K ) )"),
        ("q1", "syl", "s1 q1i"),
        ("q2i", "fallfacbc", "", "|- ( ( N e. NN0 /\\ K e. NN0 ) -> "
         f"( N FallFac K ) = ( ( ! ` K ) x. {D_} ) )"),
        ("q2", "syl2anc", "n k q2i"),
        ("q3i", "fallfacmulsub", "", "|- ( ( N e. CC /\\ S e. ( 0 ... K ) ) "
         f"-> ( {FF1} x. {FF2} ) = ( N FallFac K ) )"),
        ("q3", "syl2anc", "nc s1 q3i"),
        ("q4i", "fallfacbc", "", "|- ( ( ( N - S ) e. NN0 /\\ ( K - S ) e. "
         f"NN0 ) -> {FF1} = ( {C_} x. {E_} ) )"),
        ("q4", "syl2anc", "ns ks q4i"),
        ("q5i", "fallfacbc", "", "|- ( ( N e. NN0 /\\ S e. NN0 ) -> "
         f"{FF2} = ( {B_} x. {F_} ) )"),
        ("q5", "syl2anc", "n s q5i"),
        ("l1", "oveq12d", "q4 q5", f"|- ( {SS} -> ( {FF1} x. {FF2} ) = "
         f"( ( {C_} x. {E_} ) x. ( {B_} x. {F_} ) ) )"),
        ("l2", "eqtr3d", "q3 l1"),
        ("r1", "oveq1d", "q1", f"|- ( {SS} -> ( ( ( {A_} x. {B_} ) x. {C_} )"
         f" x. {D_} ) = ( ( ! ` K ) x. {D_} ) )"),
        ("r2", "eqtr4d", "r1 q2"),
        ("mm", "eqtrd", "r2 l2"),
        # Rearrange both sides around ( S! x. ( K - S )! ) .
        ("t1", "mulassd", "a b c"),
        ("t2", "oveq1d", "t1", f"|- ( {SS} -> ( ( ( {A_} x. {B_} ) x. {C_} )"
         f" x. {D_} ) = ( ( {A_} x. {BC} ) x. {D_} ) )"),
        ("bc", "mulcld", "b c"),
        ("t3", "mul32d", "a bc d"),
        ("ad", "mulcld", "a d"),
        ("t4", "mulcomd", "ad bc"),
        ("t5", "eqtrd", "t2 t3"),
        ("t6", "eqtrd", "t5 t4"),
        ("u1", "mul4d", "c e b f"),
        ("u2", "mulcomd", "c b"),
        ("u3", "oveq1d", "u2", f"|- ( {SS} -> ( ( {C_} x. {B_} ) x. "
         f"( {E_} x. {F_} ) ) = ( {BC} x. {EF} ) )"),
        ("u4", "eqtrd", "u1 u3"),
        ("w", "3eqtr3d", "mm t6 u4"),
        ("ef", "mulcld", "e f"),
        ("bcn", "mulne0d", "b c bn cn"),
        ("can", "mulcanad", "ad ef bc bcn w"),
        ("v1", "mulcomd", "d a"),
        ("v2", "mulcomd", "f e"),
        ("qed", "3eqtr4d", "can v1 v2"),
    ],
)

ALL = [fallfacrisefac, risefacbc, facdvdsrisefac, fallfacgt0, bcmulp1, bcmul]
