"""Finite integer ranges, second pass: disjointness, images under
translations and restrictions by a bound, from Mathlib's interval files."""
AUTHOR = "opus"
FB = "Mathlib.Order.Interval.Finset.Basic"
SD = "Mathlib.Order.Interval.Set.Disjoint"
AB = "Mathlib.Algebra.Order.Interval.Finset.Basic"
FN = "Mathlib.Order.Interval.Finset.Nat"


def thm(label, lean, module, text, ante, concl, steps, dv=None):
    """Packs one closed theorem ` ( ante -> concl ) `."""
    t = dict(
        label=label, lean=lean, module=module, text=text, hyps=[],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


# Set.Ico_disjoint_Ico
A2 = "( ( K e. ZZ /\\ L e. ZZ ) /\\ ( M e. ZZ /\\ N e. ZZ ) )"
X = "if ( K <_ M , M , K )"
Y = "if ( L <_ N , L , N )"
I2 = "( ( K ..^ L ) i^i ( M ..^ N ) )"
fzoin0bi = thm(
    "fzoin0bi", "Set.Ico__disjoint__Ico", SD,
    "Two half-open ranges of integers are disjoint exactly when the smaller "
    "upper bound is at most the larger lower bound.  Compare ~ fzoin and "
    "~ fzodisj .",
    A2, f"( {I2} = (/) <-> {Y} <_ {X} )",
    [
        ("a", "fzoin", "", f"|- ( {A2} -> {I2} = ( {X} ..^ {Y} ) )"),
        ("b", "eqeq1d", "a", f"|- ( {A2} -> ( {I2} = (/) <-> "
         f"( {X} ..^ {Y} ) = (/) ) )"),
        ("k", "simpll", "", f"|- ( {A2} -> K e. ZZ )"),
        ("l", "simplr", "", f"|- ( {A2} -> L e. ZZ )"),
        ("m", "simprl", "", f"|- ( {A2} -> M e. ZZ )"),
        ("n", "simprr", "", f"|- ( {A2} -> N e. ZZ )"),
        ("x0", "ifcl", "", f"|- ( ( M e. ZZ /\\ K e. ZZ ) -> {X} e. ZZ )"),
        ("x", "syl2anc", "m k x0"),
        ("y0", "ifcl", "", f"|- ( ( L e. ZZ /\\ N e. ZZ ) -> {Y} e. ZZ )"),
        ("y", "syl2anc", "l n y0"),
        ("c0", "fzon", "", f"|- ( ( {X} e. ZZ /\\ {Y} e. ZZ ) -> "
         f"( {Y} <_ {X} <-> ( {X} ..^ {Y} ) = (/) ) )"),
        ("c", "syl2anc", "x y c0"),
        ("qed", "bitr4d", "b c"),
    ],
)

# Finset.image_add_left_Icc
A8 = "( M e. ZZ /\\ N e. ZZ /\\ K e. ZZ )"
C8 = f"( {A8} /\\ x e. ZZ )"
FL = "( x e. ZZ |-> ( K + x ) )"
FR = "( x e. ZZ |-> ( x + K ) )"
DV8 = ["$d x K $.", "$d x M $.", "$d x N $."]
fzimaaddl = thm(
    "fzimaaddl", "Finset.image__add__left__Icc", AB,
    "The image of a finite set of sequential integers under a translation "
    "written with the constant on the left.  Compare ~ fzimaadd .",
    A8, f"( {FL} \" ( M ... N ) ) = ( ( K + M ) ... ( K + N ) )",
    [
        ("ck", "simpl3", "", f"|- ( {C8} -> K e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {C8} -> x e. ZZ )"),
        ("ckc", "zcnd", "ck"), ("cxc", "zcnd", "cx"),
        ("cm", "addcomd", "ckc cxc", f"|- ( {C8} -> ( K + x ) = "
         "( x + K ) )"),
        ("f", "mpteq2dva", "cm", f"|- ( {A8} -> {FL} = {FR} )"),
        ("g", "imaeq1d", "f", f"|- ( {A8} -> ( {FL} \" ( M ... N ) ) = "
         f"( {FR} \" ( M ... N ) ) )"),
        ("h", "fzimaadd", "", f"|- ( {A8} -> ( {FR} \" ( M ... N ) ) = "
         "( ( M + K ) ... ( N + K ) ) )"),
        ("i", "eqtrd", "g h"),
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("mc", "zcnd", "m"), ("nc", "zcnd", "n"), ("kc", "zcnd", "k"),
        ("j1", "addcomd", "mc kc", f"|- ( {A8} -> ( M + K ) = "
         "( K + M ) )"),
        ("j2", "addcomd", "nc kc", f"|- ( {A8} -> ( N + K ) = "
         "( K + N ) )"),
        ("j", "oveq12d", "j1 j2", f"|- ( {A8} -> ( ( M + K ) ... "
         "( N + K ) ) = ( ( K + M ) ... ( K + N ) ) )"),
        ("qed", "eqtrd", "i j"),
    ],
    dv=DV8,
)

# Nat.image_sub_const_Ico
FS = "( x e. ZZ |-> ( x - K ) )"
FN2 = "( x e. ZZ |-> ( x + -u K ) )"
fzoimasub = thm(
    "fzoimasub", "Nat.image__sub__const__Ico", FN,
    "The image of a half-open range of integers under subtraction of a "
    "constant.  Over the integers no bound on the constant is needed.  "
    "Compare ~ fzoimaadd .",
    A8, f"( {FS} \" ( M ..^ N ) ) = ( ( M - K ) ..^ ( N - K ) )",
    [
        ("ck", "simpl3", "", f"|- ( {C8} -> K e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {C8} -> x e. ZZ )"),
        ("ckc", "zcnd", "ck"), ("cxc", "zcnd", "cx"),
        ("cm", "negsubd", "cxc ckc", f"|- ( {C8} -> ( x + -u K ) = "
         "( x - K ) )"),
        ("cn", "eqcomd", "cm"),
        ("f", "mpteq2dva", "cn", f"|- ( {A8} -> {FS} = {FN2} )"),
        ("g", "imaeq1d", "f", f"|- ( {A8} -> ( {FS} \" ( M ..^ N ) ) = "
         f"( {FN2} \" ( M ..^ N ) ) )"),
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("nk", "znegcld", "k"),
        ("h0", "fzoimaadd", "", "|- ( ( M e. ZZ /\\ N e. ZZ /\\ -u K e. ZZ ) "
         f"-> ( {FN2} \" ( M ..^ N ) ) = ( ( M + -u K ) ..^ "
         "( N + -u K ) ) )"),
        ("h", "syl3anc", "m n nk h0"),
        ("i", "eqtrd", "g h"),
        ("mc", "zcnd", "m"), ("nc", "zcnd", "n"), ("kc", "zcnd", "k"),
        ("j1", "negsubd", "mc kc", f"|- ( {A8} -> ( M + -u K ) = "
         "( M - K ) )"),
        ("j2", "negsubd", "nc kc", f"|- ( {A8} -> ( N + -u K ) = "
         "( N - K ) )"),
        ("j", "oveq12d", "j1 j2", f"|- ( {A8} -> ( ( M + -u K ) ..^ "
         "( N + -u K ) ) = ( ( M - K ) ..^ ( N - K ) ) )"),
        ("qed", "eqtrd", "i j"),
    ],
    dv=DV8,
)

# Finset.Ico_filter_lt
C9 = f"( {A8} /\\ x e. ( M ..^ N ) )"
YK = "if ( N <_ K , N , K )"
fzorablt = thm(
    "fzorablt", "Finset.Ico__filter__lt", FB,
    "The integers of a half-open range below a bound form a half-open range "
    "up to the smaller of the two upper bounds.  Compare ~ fzoin .",
    A8, f"{{ x e. ( M ..^ N ) | x < K }} = ( M ..^ {YK} )",
    [
        ("cm", "simpl1", "", f"|- ( {C9} -> M e. ZZ )"),
        ("ck", "simpl3", "", f"|- ( {C9} -> K e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {C9} -> x e. ( M ..^ N ) )"),
        ("cz0", "elfzoelz", "", "|- ( x e. ( M ..^ N ) -> x e. ZZ )"),
        ("cz", "syl", "cx cz0"),
        ("e0", "elfzo", "", "|- ( ( x e. ZZ /\\ M e. ZZ /\\ K e. ZZ ) -> "
         "( x e. ( M ..^ K ) <-> ( M <_ x /\\ x < K ) ) )"),
        ("e", "syl3anc", "cz cm ck e0"),
        ("l0", "elfzole1", "", "|- ( x e. ( M ..^ N ) -> M <_ x )"),
        ("l", "syl", "cx l0"),
        ("b", "biantrurd", "l", f"|- ( {C9} -> ( x < K <-> ( M <_ x /\\ "
         "x < K ) ) )"),
        ("c", "bitr4d", "b e"),
        ("r", "rabbidva", "c", f"|- ( {A8} -> {{ x e. ( M ..^ N ) | "
         "x < K } = { x e. ( M ..^ N ) | x e. ( M ..^ K ) } )"),
        ("d", "dfin5", "", "|- ( ( M ..^ N ) i^i ( M ..^ K ) ) = "
         "{ x e. ( M ..^ N ) | x e. ( M ..^ K ) }"),
        ("r2", "eqtr4di", "r d"),
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("i0", "fzoin", "", "|- ( ( ( M e. ZZ /\\ N e. ZZ ) /\\ ( M e. ZZ "
         "/\\ K e. ZZ ) ) -> ( ( M ..^ N ) i^i ( M ..^ K ) ) = "
         f"( if ( M <_ M , M , M ) ..^ {YK} ) )"),
        ("i", "syl22anc", "m n m k i0"),
        ("r3", "eqtrd", "r2 i"),
        ("f0", "ifid", "", "|- if ( M <_ M , M , M ) = M"),
        ("f", "oveq1i", "f0", f"|- ( if ( M <_ M , M , M ) ..^ {YK} ) = "
         f"( M ..^ {YK} )"),
        ("qed", "eqtrdi", "r3 f"),
    ],
    dv=DV8,
)

# Finset.Ico_filter_le
XK = "if ( M <_ K , K , M )"
fzorable = thm(
    "fzorable", "Finset.Ico__filter__le", FB,
    "The integers of a half-open range at or above a bound form a half-open "
    "range from the larger of the two lower bounds.  Compare ~ fzoin .",
    A8, f"{{ x e. ( M ..^ N ) | K <_ x }} = ( {XK} ..^ N )",
    [
        ("cn", "simpl2", "", f"|- ( {C9} -> N e. ZZ )"),
        ("ck", "simpl3", "", f"|- ( {C9} -> K e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {C9} -> x e. ( M ..^ N ) )"),
        ("cz0", "elfzoelz", "", "|- ( x e. ( M ..^ N ) -> x e. ZZ )"),
        ("cz", "syl", "cx cz0"),
        ("e0", "elfzo", "", "|- ( ( x e. ZZ /\\ K e. ZZ /\\ N e. ZZ ) -> "
         "( x e. ( K ..^ N ) <-> ( K <_ x /\\ x < N ) ) )"),
        ("e", "syl3anc", "cz ck cn e0"),
        ("l0", "elfzolt2", "", "|- ( x e. ( M ..^ N ) -> x < N )"),
        ("l", "syl", "cx l0"),
        ("b", "biantrud", "l", f"|- ( {C9} -> ( K <_ x <-> ( K <_ x /\\ "
         "x < N ) ) )"),
        ("c", "bitr4d", "b e"),
        ("r", "rabbidva", "c", f"|- ( {A8} -> {{ x e. ( M ..^ N ) | "
         "K <_ x } = { x e. ( M ..^ N ) | x e. ( K ..^ N ) } )"),
        ("d", "dfin5", "", "|- ( ( M ..^ N ) i^i ( K ..^ N ) ) = "
         "{ x e. ( M ..^ N ) | x e. ( K ..^ N ) }"),
        ("r2", "eqtr4di", "r d"),
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("i0", "fzoin", "", "|- ( ( ( M e. ZZ /\\ N e. ZZ ) /\\ ( K e. ZZ "
         "/\\ N e. ZZ ) ) -> ( ( M ..^ N ) i^i ( K ..^ N ) ) = "
         f"( {XK} ..^ if ( N <_ N , N , N ) ) )"),
        ("i", "syl22anc", "m n k n i0"),
        ("r3", "eqtrd", "r2 i"),
        ("f0", "ifid", "", "|- if ( N <_ N , N , N ) = N"),
        ("f", "oveq2i", "f0", f"|- ( {XK} ..^ if ( N <_ N , N , N ) ) = "
         f"( {XK} ..^ N )"),
        ("qed", "eqtrdi", "r3 f"),
    ],
    dv=DV8,
)

ALL = [fzoin0bi, fzimaaddl, fzoimasub, fzorablt, fzorable]
