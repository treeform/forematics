"""Normed groups: four-term triangle inequality and distance bounds."""
AUTHOR = "opus"
GB = "Mathlib.Analysis.Normed.Group.Basic"
HX = ("x", "|- X = ( Base ` G )")
HN = ("n", "|- N = ( norm ` G )")
HP = ("p", "|- .+ = ( +g ` G )")
HM = ("m", "|- .- = ( -g ` G )")
NG = "G e. NrmGrp"
Q4 = f"( {NG} /\\ ( A e. X /\\ B e. X ) /\\ ( C e. X /\\ D e. X ) )"
P3 = f"( {NG} /\\ A e. X /\\ B e. X )"
ABC = "( ( A .+ B ) .+ C )"
S3 = "( ( ( N ` A ) + ( N ` B ) ) + ( N ` C ) )"


def ncl(name, a, fa):
    """Returns steps proving that the norm of ` a ` is real."""
    return [
        (name + "i", "nmcl", "x n",
         f"|- ( ( {NG} /\\ {a} e. X ) -> ( N ` {a} ) e. RR )"),
        (name, "syl2anc", f"g {fa} {name}i"),
    ]


def gcl(name, a, b, fa, fb):
    """Returns steps proving that ` ( a .+ b ) ` lies in the base set."""
    return [
        (name + "i", "grpcl", "x p",
         f"|- ( ( G e. Grp /\\ {a} e. X /\\ {b} e. X ) -> "
         f"( {a} .+ {b} ) e. X )"),
        (name, "syl3anc", f"gr {fa} {fb} {name}i"),
    ]


nmtri4 = dict(
    label="nmtri4", lean="norm__add<HTML>&#8324;</HTML>__le", module=GB,
    text="Triangle inequality for the norm of a sum of four elements of a "
    "normed group.  Compare ~ nmtri3 .",
    hyps=[HX, HN, HP],
    concl=f"|- ( {Q4} -> ( N ` ( {ABC} .+ D ) ) <_ ( {S3} + ( N ` D ) ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {Q4} -> {NG} )"),
        ("ab", "simp2", "", f"|- ( {Q4} -> ( A e. X /\\ B e. X ) )"),
        ("a", "simpld", "ab"),
        ("b", "simprd", "ab"),
        ("cd", "simp3", "", f"|- ( {Q4} -> ( C e. X /\\ D e. X ) )"),
        ("c", "simpld", "cd"),
        ("d", "simprd", "cd"),
        ("gri", "ngpgrp", "", f"|- ( {NG} -> G e. Grp )"),
        ("gr", "syl", "g gri"),
    ] + gcl("s2", "A", "B", "a", "b") + gcl("s3", "( A .+ B )", "C", "s2", "c")
    + gcl("s4", ABC, "D", "s3", "d") + [
        ("t1i", "nmtri", "x n p",
         f"|- ( ( {NG} /\\ {ABC} e. X /\\ D e. X ) -> "
         f"( N ` ( {ABC} .+ D ) ) <_ ( ( N ` {ABC} ) + ( N ` D ) ) )"),
        ("t1", "syl3anc", "g s3 d t1i"),
        ("t2i", "nmtri3", "x n p",
         f"|- ( ( {NG} /\\ ( A e. X /\\ B e. X /\\ C e. X ) ) -> "
         f"( N ` {ABC} ) <_ {S3} )"),
        ("t2", "syl13anc", "g a b c t2i"),
    ] + ncl("na", "A", "a") + ncl("nb", "B", "b") + ncl("nc", "C", "c")
    + ncl("nd", "D", "d") + ncl("n3", ABC, "s3")
    + ncl("n4", f"( {ABC} .+ D )", "s4") + [
        ("u2", "readdcld", "na nb"),
        ("u3", "readdcld", "u2 nc"),
        ("v1", "readdcld", "n3 nd"),
        ("v2", "readdcld", "u3 nd"),
        ("l1b", "leadd1d", "n3 u3 nd"),
        ("l1", "mpbid", "t2 l1b"),
        ("qed", "letrd", "n4 v1 v2 t1 l1"),
    ],
)

ngpdsle = dict(
    label="ngpdsle", lean="dist__le__norm__add__norm", module=GB,
    text="The distance between two elements of a normed group is at most "
    "the sum of their norms.  Compare ~ nmmtri .",
    hyps=[HX, HN, ("d", "|- D = ( dist ` G )")],
    concl=f"|- ( {P3} -> ( A D B ) <_ ( ( N ` A ) + ( N ` B ) ) )",
    steps=[
        ("me", "eqid", "", "|- ( -g ` G ) = ( -g ` G )"),
        ("e", "ngpds", "n x me d",
         f"|- ( {P3} -> ( A D B ) = ( N ` ( A ( -g ` G ) B ) ) )"),
        ("t", "nmmtri", "x n me",
         f"|- ( {P3} -> ( N ` ( A ( -g ` G ) B ) ) <_ "
         "( ( N ` A ) + ( N ` B ) ) )"),
        ("qed", "eqbrtrd", "e t"),
    ],
)

AB = "( A .- B )"
nmsuble0 = dict(
    label="nmsuble0", lean="eq__of__norm__sub__le__zero", module=GB,
    text="If the norm of a difference in a normed group is at most zero, "
    "the two elements are equal.  Compare ~ nmle0 and ~ nmsubeq0 .",
    hyps=[HX, HN, HM],
    concl=f"|- ( ( {P3} /\\ ( N ` {AB} ) <_ 0 ) -> A = B )",
    steps=[
        ("g", "simp1", "", f"|- ( {P3} -> {NG} )"),
        ("a", "simp2", "", f"|- ( {P3} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {P3} -> B e. X )"),
        ("gri", "ngpgrp", "", f"|- ( {NG} -> G e. Grp )"),
        ("gr", "syl", "g gri"),
        ("si", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> {AB} e. X )"),
        ("s", "syl3anc", "gr a b si"),
        ("ze", "eqid", "", "|- ( 0g ` G ) = ( 0g ` G )"),
        ("li", "nmle0", "x n ze",
         f"|- ( ( {NG} /\\ {AB} e. X ) -> "
         f"( ( N ` {AB} ) <_ 0 <-> {AB} = ( 0g ` G ) ) )"),
        ("l", "syl2anc", "g s li"),
        ("ri", "grpsubeq0", "x ze m",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> "
         f"( {AB} = ( 0g ` G ) <-> A = B ) )"),
        ("r", "syl3anc", "gr a b ri"),
        ("e", "bitrd", "l r"),
        ("qed", "biimpa", "e"),
    ],
)

ALL = [nmtri4, ngpdsle, nmsuble0]
