"""Group homomorphisms composed with pointwise operations (Mathlib Hom)."""
AUTHOR = "opus"
HDEFS = "Mathlib.Algebra.Group.Hom.Defs"
NAMES = {
    "b": "|- B = ( Base ` S )",
    "m": "|- .- = ( -g ` S )",
    "n": "|- N = ( -g ` T )",
    "y": "|- M = ( invg ` S )",
    "z": "|- N = ( invg ` T )",
}
FH = "F e. ( S GrpHom T )"
C = "( Base ` T )"


def thm(label, lean, text, hyps, concl, steps, dv):
    """Packs one theorem with hypotheses named by single letters."""
    return dict(
        label=label, lean=lean, module=HDEFS, text=text,
        hyps=[(c, NAMES[c]) for c in hyps], concl=concl, steps=steps,
        dvlines=dv,
    )


def dvs(bound, others):
    """Returns ` $d ` lines keeping the bound variables apart."""
    out = [f"$d {' '.join(bound)} $."] if len(bound) > 1 else []
    for v in others:
        out.append(f"$d {' '.join(bound)} {v} $.")
    return out


PH = f"( {FH} /\\ X e. ( B ^m I ) /\\ Y e. ( B ^m I ) )"
CX = f"( {PH} /\\ ( x e. B /\\ y e. B ) )"

ghmvsub = thm(
    "ghmvsub", "map__comp__div",
    "A group homomorphism composed with a pointwise difference of tuples is "
    "the pointwise difference of the compositions.  Compare ~ mhmvlin .",
    "bmn", f"|- ( {PH} -> ( F o. ( X oF .- Y ) ) = "
    "( ( F o. X ) oF N ( F o. Y ) ) )",
    [
        ("f", "simp1", "", f"|- ( {PH} -> {FH} )"),
        ("xm", "simp2", "", f"|- ( {PH} -> X e. ( B ^m I ) )"),
        ("ym", "simp3", "", f"|- ( {PH} -> Y e. ( B ^m I ) )"),
        ("xf0", "elmapi", "", "|- ( X e. ( B ^m I ) -> X : I --> B )"),
        ("xf", "syl", "xm xf0"),
        ("yf0", "elmapi", "", "|- ( Y e. ( B ^m I ) -> Y : I --> B )"),
        ("yf", "syl", "ym yf0"),
        ("c", "eqid", "", f"|- {C} = {C}"),
        ("ff0", "ghmf", "b c", f"|- ( {FH} -> F : B --> {C} )"),
        ("ff", "syl", "f ff0"),
        ("fn", "ffnd", "ff"),
        ("ie0", "elmapex", "", "|- ( X e. ( B ^m I ) -> ( B e. _V /\\ "
         "I e. _V ) )"),
        ("ie1", "syl", "xm ie0"),
        ("ie", "simprd", "ie1"),
        ("cf", "simpl1", "", f"|- ( {CX} -> {FH} )"),
        ("cx", "simprl", "", f"|- ( {CX} -> x e. B )"),
        ("cy", "simprr", "", f"|- ( {CX} -> y e. B )"),
        ("g10", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g1", "syl", "cf g10"),
        ("cl0", "grpsubcl", "b m", "|- ( ( S e. Grp /\\ x e. B /\\ "
         "y e. B ) -> ( x .- y ) e. B )"),
        ("cl", "syl3anc", "g1 cx cy cl0"),
        ("hm0", "ghmsub", "b m n", f"|- ( ( {FH} /\\ x e. B /\\ y e. B ) -> "
         "( F ` ( x .- y ) ) = ( ( F ` x ) N ( F ` y ) ) )"),
        ("hm", "syl3anc", "cf cx cy hm0"),
        ("qed", "coof", "xf yf fn ie cl hm"),
    ],
    dvs(["x", "y"], ["B", "F", "I", "N", "S", "T", "X", "Y", ".-"]),
)

FM = "( F o. M )"
NF = "( N o. F )"
CXI = f"( {FH} /\\ x e. B )"

ghmvinv = thm(
    "ghmvinv", "map__comp__inv",
    "A group homomorphism composed with a pointwise inverse is the "
    "pointwise inverse of the composition.  Compare ~ ghminv .",
    "byz", f"|- ( {FH} -> ( F o. ( M o. X ) ) = ( N o. ( F o. X ) ) )",
    [
        ("c", "eqid", "", f"|- {C} = {C}"),
        ("g1", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g2", "ghmgrp2", "", f"|- ( {FH} -> T e. Grp )"),
        ("ff", "ghmf", "b c", f"|- ( {FH} -> F : B --> {C} )"),
        ("mf0", "grpinvf", "b y", "|- ( S e. Grp -> M : B --> B )"),
        ("mf", "syl", "g1 mf0"),
        ("nf0", "grpinvf", "c z", f"|- ( T e. Grp -> N : {C} --> {C} )"),
        ("nf", "syl", "g2 nf0"),
        ("c10", "fco", "", f"|- ( ( F : B --> {C} /\\ M : B --> B ) -> "
         f"{FM} : B --> {C} )"),
        ("c1", "syl2anc", "ff mf c10"),
        ("fn1", "ffnd", "c1"),
        ("c20", "fco", "", f"|- ( ( N : {C} --> {C} /\\ F : B --> {C} ) -> "
         f"{NF} : B --> {C} )"),
        ("c2", "syl2anc", "nf ff c20"),
        ("fn2", "ffnd", "c2"),
        ("pm", "adantr", "mf", f"|- ( {CXI} -> M : B --> B )"),
        ("pf", "adantr", "ff", f"|- ( {CXI} -> F : B --> {C} )"),
        ("px", "simpr", "", f"|- ( {CXI} -> x e. B )"),
        ("v10", "fvco3", "", "|- ( ( M : B --> B /\\ x e. B ) -> "
         f"( {FM} ` x ) = ( F ` ( M ` x ) ) )"),
        ("v1", "syl2anc", "pm px v10"),
        ("v20", "fvco3", "", f"|- ( ( F : B --> {C} /\\ x e. B ) -> "
         f"( {NF} ` x ) = ( N ` ( F ` x ) ) )"),
        ("v2", "syl2anc", "pf px v20"),
        ("v3", "ghminv", "b y z", f"|- ( {CXI} -> ( F ` ( M ` x ) ) = "
         "( N ` ( F ` x ) ) )"),
        ("v", "3eqtr4d", "v3 v1 v2"),
        ("r", "ralrimiva", "v"),
        ("e0", "eqfnfv", "", f"|- ( ( {FM} Fn B /\\ {NF} Fn B ) -> "
         f"( {FM} = {NF} <-> A. x e. B ( {FM} ` x ) = ( {NF} ` x ) ) )"),
        ("e1", "syl2anc", "fn1 fn2 e0"),
        ("e", "mpbird", "r e1"),
        ("c3", "coeq1d", "e", f"|- ( {FH} -> ( {FM} o. X ) = "
         f"( {NF} o. X ) )"),
        ("a1", "coass", "", f"|- ( {FM} o. X ) = ( F o. ( M o. X ) )"),
        ("a2", "coass", "", f"|- ( {NF} o. X ) = ( N o. ( F o. X ) )"),
        ("qed", "3eqtr3g", "c3 a1 a2"),
    ],
    dvs(["x"], ["B", "F", "M", "N", "S", "T"]),
)

ALL = [ghmvsub, ghmvinv]
