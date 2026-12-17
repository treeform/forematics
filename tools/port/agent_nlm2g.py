"""Normed groups: a bound on the difference of two norms, from Mathlib."""
AUTHOR = "opus"
GB = "Mathlib.Analysis.Normed.Group.Basic"
P = "( G e. NrmGrp /\\ A e. X /\\ B e. X )"
AB = "( A .- B )"
NAB = f"( N ` {AB} )"
NB = "( N ` B )"
NS = "( N ` ( A .+ B ) )"

nmaddsuble = dict(
    label="nmaddsuble", lean="norm__add__sub__norm__sub__le__two__mul",
    module=GB,
    text="The norm of a sum minus the norm of the corresponding difference "
    "in a normed group is at most twice the norm of the second term.  "
    "Compare ~ nmtri3 .",
    hyps=[("x", "|- X = ( Base ` G )"), ("n", "|- N = ( norm ` G )"),
          ("p", "|- .+ = ( +g ` G )"), ("m", "|- .- = ( -g ` G )")],
    concl=f"|- ( {P} -> ( {NS} - {NAB} ) <_ ( 2 x. {NB} ) )",
    steps=[
        ("g", "simp1", "", f"|- ( {P} -> G e. NrmGrp )"),
        ("a", "simp2", "", f"|- ( {P} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {P} -> B e. X )"),
        ("gri", "ngpgrp", "", "|- ( G e. NrmGrp -> G e. Grp )"),
        ("gr", "syl", "g gri"),
        ("abi", "grpsubcl", "x m",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> {AB} e. X )"),
        ("ab", "syl3anc", "gr a b abi"),
        ("spi", "grpcl", "x p",
         "|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> ( A .+ B ) e. X )"),
        ("sp", "syl3anc", "gr a b spi"),
        ("e1i", "grpnpcan", "x p m",
         f"|- ( ( G e. Grp /\\ A e. X /\\ B e. X ) -> "
         f"( {AB} .+ B ) = A )"),
        ("e1", "syl3anc", "gr a b e1i"),
        ("e2", "oveq1d", "e1",
         f"|- ( {P} -> ( ( {AB} .+ B ) .+ B ) = ( A .+ B ) )"),
        ("e3", "fveq2d", "e2",
         f"|- ( {P} -> ( N ` ( ( {AB} .+ B ) .+ B ) ) = {NS} )"),
        ("t1i", "nmtri3", "x n p",
         f"|- ( ( G e. NrmGrp /\\ ( {AB} e. X /\\ B e. X /\\ B e. X ) ) -> "
         f"( N ` ( ( {AB} .+ B ) .+ B ) ) <_ "
         f"( ( {NAB} + {NB} ) + {NB} ) )"),
        ("t1", "syl13anc", "g ab b b t1i"),
        ("t2", "eqbrtrrd", "e3 t1"),
        ("nabi", "nmcl", "x n",
         f"|- ( ( G e. NrmGrp /\\ {AB} e. X ) -> {NAB} e. RR )"),
        ("nab", "syl2anc", "g ab nabi"),
        ("nbi", "nmcl", "x n",
         f"|- ( ( G e. NrmGrp /\\ B e. X ) -> {NB} e. RR )"),
        ("nb", "syl2anc", "g b nbi"),
        ("nsi", "nmcl", "x n",
         f"|- ( ( G e. NrmGrp /\\ ( A .+ B ) e. X ) -> {NS} e. RR )"),
        ("ns", "syl2anc", "g sp nsi"),
        ("cab", "recnd", "nab"),
        ("cb", "recnd", "nb"),
        ("s1", "addassd", "cab cb cb"),
        ("s2", "2timesd", "cb"),
        ("s3", "oveq2d", "s2",
         f"|- ( {P} -> ( {NAB} + ( 2 x. {NB} ) ) = "
         f"( {NAB} + ( {NB} + {NB} ) ) )"),
        ("s4", "eqtr4d", "s1 s3"),
        ("t3", "breqtrd", "t2 s4"),
        ("2r", "2re", ""),
        ("2rd", "a1i", "2r", f"|- ( {P} -> 2 e. RR )"),
        ("tb", "remulcld", "2rd nb"),
        ("l", "lesubadd2d", "ns nab tb"),
        ("qed", "mpbird", "t3 l"),
    ],
)

ALL = [nmaddsuble]
