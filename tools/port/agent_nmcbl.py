"""Closed balls and spheres in normed groups, from Mathlib."""
AUTHOR = "opus"
GB = "Mathlib.Analysis.Normed.Group.Basic"
NAMES = {
    "n": "|- N = ( norm ` G )",
    "x": "|- X = ( Base ` G )",
    "m": "|- .- = ( -g ` G )",
    "z": "|- .0. = ( 0g ` G )",
    "d": "|- D = ( dist ` G )",
    "s": "|- S = { z e. X | ( P D z ) <_ R }",
    "t": "|- T = { z e. X | ( P D z ) = R }",
    "s0": "|- S = { z e. X | ( .0. D z ) <_ R }",
    "t0": "|- T = { z e. X | ( .0. D z ) = R }",
}
SM = "( -g ` G )"
EM = ("em", "eqid", "", f"|- {SM} = {SM}")
H3 = "( G e. NrmGrp /\\ P e. X /\\ A e. X )"
H2 = "( G e. NrmGrp /\\ A e. X )"


def hyps(names):
    """Returns the hypotheses with the given short names."""
    return [(n, NAMES[n]) for n in names.split()]


def dv(*names):
    """Returns distinct variable lines for the bound variable z."""
    out = [""]
    for v in names:
        item = f"$d z {v} $."
        if out[-1] and len(out[-1]) + len(item) + 5 > 79:
            out.append("")
        out[-1] = (out[-1] + "  " + item).strip()
    return out


def member(label, lean, text, ball, rel, el, ds, diff):
    """Builds membership in a closed ball or sphere in norm form."""
    hs = "n x m d " + ball
    q = f"( P D A ) {rel} R"
    goal = f"( N ` {diff} ) {rel} R"
    eq = "breq1d" if rel == "<_" else "eqeq1d"
    hn = NAMES[ball].split(" = ")[0][3:]
    return dict(
        label=label, lean=lean, module=GB, text=text, hyps=hyps(hs),
        dvlines=dv("D", "P", "R", "X", "A", "G", "N", ".-", hn),
        concl=f"|- ( {H3} -> ( A e. {hn} <-> {goal} ) )",
        steps=[
            ("e", el, ball, f"|- ( A e. {hn} <-> ( A e. X /\\ {q} ) )"),
            ("a", "simp3", "", f"|- ( {H3} -> A e. X )"),
            ("b", "biantrurd", "a",
             f"|- ( {H3} -> ( {q} <-> ( A e. X /\\ {q} ) ) )"),
            ("bc", "bicomd", "b"),
            ("c", "bitrid", "e bc"),
            ("di", ds, "n x m d",
             f"|- ( {H3} -> ( P D A ) = ( N ` {diff} ) )"),
            ("br", eq, "di", f"|- ( {H3} -> ( {q} <-> {goal} ) )"),
            ("qed", "bitrd", "c br"),
        ],
    )


def zero(label, lean, text, ball, base, rel):
    """Builds membership in a closed ball or sphere around zero."""
    hn = NAMES[ball].split(" = ")[0][3:]
    eq = "breq1d" if rel == "<_" else "eqeq1d"
    sub = f"( A {SM} .0. )"
    return dict(
        label=label, lean=lean, module=GB, text=text,
        hyps=hyps("n x z d " + ball),
        dvlines=dv("D", ".0.", "R", "X", "A", "G", "N", hn),
        concl=f"|- ( {H2} -> ( A e. {hn} <-> ( N ` A ) {rel} R ) )",
        steps=[
            ("g", "simpl", "", f"|- ( {H2} -> G e. NrmGrp )"),
            ("a", "simpr", "", f"|- ( {H2} -> A e. X )"),
            ("gri", "ngpgrp", "", "|- ( G e. NrmGrp -> G e. Grp )"),
            ("gr", "syl", "g gri"),
            ("zi", "grpidcl", "x z", "|- ( G e. Grp -> .0. e. X )"),
            ("zx", "syl", "gr zi"),
            EM,
            ("li", base, "n x em d " + ball,
             f"|- ( ( G e. NrmGrp /\\ .0. e. X /\\ A e. X ) -> "
             f"( A e. {hn} <-> ( N ` {sub} ) {rel} R ) )"),
            ("l", "syl3anc", "g zx a li"),
            ("si", "grpsubid1", "x z em",
             f"|- ( ( G e. Grp /\\ A e. X ) -> {sub} = A )"),
            ("s", "syl2anc", "gr a si"),
            ("f", "fveq2d", "s", f"|- ( {H2} -> ( N ` {sub} ) = ( N ` A ) )"),
            ("br", eq, "f",
             f"|- ( {H2} -> ( ( N ` {sub} ) {rel} R <-> ( N ` A ) {rel} R ) )"),
            ("qed", "bitrd", "l br"),
        ],
    )


ngpelcbl = member(
    "ngpelcbl", "mem__closedBall__iff__norm",
    "Membership in a closed ball of a normed group, written as the set of "
    "points within distance ` R ` of ` P ` , in terms of the norm of a "
    "difference.  Compare ~ ngpelbl .",
    "s", "<_", "cblel", "ngpdsr", "( A .- P )",
)

ngpelcbl2 = member(
    "ngpelcbl2", "mem__closedBall__iff__norm'",
    "Membership in a closed ball of a normed group, in terms of the norm of "
    "the difference taken the other way.  Compare ~ ngpelbl2 .",
    "s", "<_", "cblel", "ngpds", "( P .- A )",
)

ngpelcbl0 = zero(
    "ngpelcbl0", "mem__closedBall__zero__iff",
    "Membership in a closed ball around zero of a normed group.  Compare ~ "
    "ngpelbl0 .",
    "s0", "ngpelcbl", "<_",
)

ngpelsph = member(
    "ngpelsph", "mem__sphere__iff__norm",
    "Membership in a sphere of a normed group, written as the set of points "
    "at distance ` R ` from ` P ` , in terms of the norm of a difference.  "
    "Compare ~ sphel .",
    "t", "=", "sphel", "ngpdsr", "( A .- P )",
)

ngpelsph0 = zero(
    "ngpelsph0", "mem__sphere__zero__iff__norm",
    "Membership in a sphere around zero of a normed group.  Compare ~ "
    "ngpelsph .",
    "t0", "ngpelsph", "=",
)

L5 = ("( G e. NrmGrp /\\ ( A e. X /\\ B e. X ) /\\ "
      "( R e. RR /\\ ( A D B ) <_ R ) )")
AB = "( A .- B )"

nmleds = dict(
    label="nmleds", lean="norm__le__norm__add__const__of__dist__le",
    module=GB,
    text="If the distance between two elements of a normed group is at most "
    "` R ` , the norm of the first is at most the norm of the second plus "
    "` R ` .  Compare ~ nmlesub .",
    hyps=hyps("n x m d"),
    concl=f"|- ( {L5} -> ( N ` A ) <_ ( ( N ` B ) + R ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {L5} -> G e. NrmGrp )"),
        ("ab", "simp2", "", f"|- ( {L5} -> ( A e. X /\\ B e. X ) )"),
        ("a", "simpld", "ab"),
        ("b", "simprd", "ab"),
        ("rl", "simp3", "", f"|- ( {L5} -> ( R e. RR /\\ ( A D B ) <_ R ) )"),
        ("r", "simpld", "rl"),
        ("le", "simprd", "rl"),
        ("di", "ngpds", "n x m d",
         "|- ( ( G e. NrmGrp /\\ A e. X /\\ B e. X ) -> "
         f"( A D B ) = ( N ` {AB} ) )"),
        ("dd", "syl3anc", "g a b di"),
        ("e", "breq1d", "dd",
         f"|- ( {L5} -> ( ( A D B ) <_ R <-> ( N ` {AB} ) <_ R ) )"),
        ("lt", "mpbid", "le e"),
        ("ui", "nmlesub", "x n m",
         "|- ( ( G e. NrmGrp /\\ A e. X /\\ B e. X ) -> "
         f"( N ` A ) <_ ( ( N ` B ) + ( N ` {AB} ) ) )"),
        ("u", "syl3anc", "g a b ui"),
        ("gri", "ngpgrp", "", "|- ( G e. NrmGrp -> G e. Grp )"),
        ("gr", "syl", "g gri"),
        ("si", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> {AB} e. X )"),
        ("s", "syl3anc", "gr a b si"),
        ("nai", "nmcl", "x n", "|- ( ( G e. NrmGrp /\\ A e. X ) -> "
         "( N ` A ) e. RR )"),
        ("na", "syl2anc", "g a nai"),
        ("nbi", "nmcl", "x n", "|- ( ( G e. NrmGrp /\\ B e. X ) -> "
         "( N ` B ) e. RR )"),
        ("nb", "syl2anc", "g b nbi"),
        ("nsi", "nmcl", "x n", f"|- ( ( G e. NrmGrp /\\ {AB} e. X ) -> "
         f"( N ` {AB} ) e. RR )"),
        ("ns", "syl2anc", "g s nsi"),
        ("la", "leadd2d", "ns r nb"),
        ("lb", "mpbid", "lt la"),
        ("s1", "readdcld", "nb ns"),
        ("s2", "readdcld", "nb r"),
        ("qed", "letrd", "na s1 s2 u lb"),
    ],
)

L3 = "( G e. NrmGrp /\\ R e. RR /\\ ( P e. X /\\ A e. S ) )"

nmlecbl = dict(
    label="nmlecbl", lean="norm__le__of__mem__closedBall", module=GB,
    text="The norm of an element of a closed ball in a normed group is at "
    "most the norm of the center plus the radius.  Compare ~ nmltbl .",
    hyps=hyps("n x d s"),
    dvlines=dv("D", "P", "R", "X", "A", "G", "N", "S"),
    concl=f"|- ( {L3} -> ( N ` A ) <_ ( ( N ` P ) + R ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {L3} -> G e. NrmGrp )"),
        ("r", "simp2", "", f"|- ( {L3} -> R e. RR )"),
        ("p", "simp3l", "", f"|- ( {L3} -> P e. X )"),
        ("as", "simp3r", "", f"|- ( {L3} -> A e. S )"),
        ("e", "cblel", "s",
         "|- ( A e. S <-> ( A e. X /\\ ( P D A ) <_ R ) )"),
        ("i", "sylib", "as e"),
        ("a", "simpld", "i"),
        ("pa", "simprd", "i"),
        EM,
        ("di", "ngpdsr", "n x em d",
         "|- ( ( G e. NrmGrp /\\ P e. X /\\ A e. X ) -> "
         f"( P D A ) = ( N ` ( A {SM} P ) ) )"),
        ("d1", "syl3anc", "g p a di"),
        ("dj", "ngpds", "n x em d",
         "|- ( ( G e. NrmGrp /\\ A e. X /\\ P e. X ) -> "
         f"( A D P ) = ( N ` ( A {SM} P ) ) )"),
        ("d2", "syl3anc", "g a p dj"),
        ("dd", "eqtr4d", "d1 d2"),
        ("e2", "breq1d", "dd",
         f"|- ( {L3} -> ( ( P D A ) <_ R <-> ( A D P ) <_ R ) )"),
        ("ap", "mpbid", "pa e2"),
        ("ap2", "jca", "a p"),
        ("r2", "jca", "r ap"),
        ("li", "nmleds", "n x em d",
         "|- ( ( G e. NrmGrp /\\ ( A e. X /\\ P e. X ) /\\ "
         "( R e. RR /\\ ( A D P ) <_ R ) ) -> "
         "( N ` A ) <_ ( ( N ` P ) + R ) )"),
        ("qed", "syl3anc", "g ap2 r2 li"),
    ],
)

ALL = [
    ngpelcbl, ngpelcbl2, ngpelcbl0, ngpelsph, ngpelsph0, nmleds, nmlecbl,
]
