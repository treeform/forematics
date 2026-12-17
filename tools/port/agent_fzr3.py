"""Finite integer ranges, third pass: the image of a half-open range under a
translation with the constant on the left."""
AUTHOR = "opus"
AB = "Mathlib.Algebra.Order.Interval.Finset.Basic"
A8 = "( M e. ZZ /\\ N e. ZZ /\\ K e. ZZ )"
C8 = f"( {A8} /\\ x e. ZZ )"
FL = "( x e. ZZ |-> ( K + x ) )"
FR = "( x e. ZZ |-> ( x + K ) )"

fzoimaaddl = dict(
    label="fzoimaaddl", lean="Finset.image__add__left__Ico", module=AB,
    text="The image of a half-open range of integers under a translation "
    "written with the constant on the left.  Compare ~ fzoimaadd and "
    "~ fzimaaddl .",
    hyps=[],
    concl=f"|- ( {A8} -> ( {FL} \" ( M ..^ N ) ) = "
    "( ( K + M ) ..^ ( K + N ) ) )",
    steps=[
        ("ck", "simpl3", "", f"|- ( {C8} -> K e. ZZ )"),
        ("cx", "simpr", "", f"|- ( {C8} -> x e. ZZ )"),
        ("ckc", "zcnd", "ck"), ("cxc", "zcnd", "cx"),
        ("cm", "addcomd", "ckc cxc", f"|- ( {C8} -> ( K + x ) = "
         "( x + K ) )"),
        ("f", "mpteq2dva", "cm", f"|- ( {A8} -> {FL} = {FR} )"),
        ("g", "imaeq1d", "f", f"|- ( {A8} -> ( {FL} \" ( M ..^ N ) ) = "
         f"( {FR} \" ( M ..^ N ) ) )"),
        ("h", "fzoimaadd", "", f"|- ( {A8} -> ( {FR} \" ( M ..^ N ) ) = "
         "( ( M + K ) ..^ ( N + K ) ) )"),
        ("i", "eqtrd", "g h"),
        ("m", "simp1", "", f"|- ( {A8} -> M e. ZZ )"),
        ("n", "simp2", "", f"|- ( {A8} -> N e. ZZ )"),
        ("k", "simp3", "", f"|- ( {A8} -> K e. ZZ )"),
        ("mc", "zcnd", "m"), ("nc", "zcnd", "n"), ("kc", "zcnd", "k"),
        ("j1", "addcomd", "mc kc", f"|- ( {A8} -> ( M + K ) = "
         "( K + M ) )"),
        ("j2", "addcomd", "nc kc", f"|- ( {A8} -> ( N + K ) = "
         "( K + N ) )"),
        ("j", "oveq12d", "j1 j2", f"|- ( {A8} -> ( ( M + K ) ..^ "
         "( N + K ) ) = ( ( K + M ) ..^ ( K + N ) ) )"),
        ("qed", "eqtrd", "i j"),
    ],
    dvlines=["$d x K $.", "$d x M $.", "$d x N $."],
)

ALL = [fzoimaaddl]
