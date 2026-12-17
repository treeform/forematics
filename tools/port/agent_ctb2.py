"""Countable subfamilies of indexed open families in second-countable
spaces, from Mathlib.Topology.Bases."""
AUTHOR = "opus"
BASES = "Mathlib.Topology.Bases"

P = "( J e. 2ndc /\\ F : A --> J )"
UA = "U_ i e. A ( F ` i )"
GOAL = f"E. x e. ~P A ( x ~<_ _om /\\ U_ i e. x ( F ` i ) = {UA} )"
CF = "( c ~<_ _om /\\ U. c = U. ran F )"
Q = f"( {P} /\\ ( c e. ~P ran F /\\ {CF} ) )"
EX = "E. z e. A ( F ` z ) = y"
GG = "( g : c --> A /\\ A. y e. c ( F ` ( g ` y ) ) = y )"
R = f"( {Q} /\\ {GG} )"
QY = f"( {Q} /\\ y e. c )"
RW = f"( {R} /\\ w e. c )"
GW = "( F ` ( g ` w ) )"
GY = "( F ` ( g ` y ) )"
IG = "U_ i e. ran g ( F ` i )"
IM = "U. ( F \" ran g )"
WITH = f"( ran g ~<_ _om /\\ {IG} = {UA} )"

twondciunctb = dict(
    label="2ndciunctb", module=BASES,
    lean="TopologicalSpace.isOpen__iUnion__countable",
    text="In a second-countable space, every indexed family of open sets "
    "has a countable subfamily with the same union.  Compare ~ 2ndcunictb .",
    hyps=[],
    dvlines=["$d c g i w x y z A $.", "$d c g i w x y z F $.",
             "$d c g i w x y z J $.", "$d c g i w x y z $."],
    concl=f"|- ( {P} -> {GOAL} )",
    steps=[
        ("j", "simpl", "", f"|- ( {P} -> J e. 2ndc )"),
        ("f", "simpr", "", f"|- ( {P} -> F : A --> J )"),
        ("rni", "frn", "", "|- ( F : A --> J -> ran F C_ J )"),
        ("rn", "syl", "f rni"),
        ("u0", "2ndcunictb", "",
         f"|- ( ( J e. 2ndc /\\ ran F C_ J ) -> E. c e. ~P ran F {CF} )"),
        ("u", "syl2anc", "j rn u0"),
        # A countable subfamily c of ran F.
        ("qf", "adantr", "f", f"|- ( {Q} -> F : A --> J )"),
        ("qfn", "ffnd", "qf", f"|- ( {Q} -> F Fn A )"),
        ("qc", "simprl", "", f"|- ( {Q} -> c e. ~P ran F )"),
        ("pwi", "elpwi", "", "|- ( c e. ~P ran F -> c C_ ran F )"),
        ("qcs", "syl", "qc pwi"),
        ("qcd", "simprrl", "", f"|- ( {Q} -> c ~<_ _om )"),
        ("qcu", "simprrr", "", f"|- ( {Q} -> U. c = U. ran F )"),
        ("cv", "vex", "", "|- c e. _V"),
        ("e0", "adantr", "qcs", f"|- ( {QY} -> c C_ ran F )"),
        ("e00", "simpr", "", f"|- ( {QY} -> y e. c )"),
        ("e1", "sseldd", "e0 e00", f"|- ( {QY} -> y e. ran F )"),
        ("e2i", "fvelrnb", "",
         f"|- ( F Fn A -> ( y e. ran F <-> {EX} ) )"),
        ("e2", "syl", "qfn e2i"),
        ("e3", "adantr", "e2", f"|- ( {QY} -> ( y e. ran F <-> {EX} ) )"),
        ("e4", "mpbid", "e1 e3"),
        ("all", "ralrimiva", "e4", f"|- ( {Q} -> A. y e. c {EX} )"),
        ("fz", "fveq2", "",
         f"|- ( z = ( g ` y ) -> ( F ` z ) = {GY} )"),
        ("sb", "eqeq1d", "fz",
         f"|- ( z = ( g ` y ) -> ( ( F ` z ) = y <-> {GY} = y ) )"),
        ("ach", "ac6sg", "sb",
         f"|- ( c e. _V -> ( A. y e. c {EX} -> E. g {GG} ) )"),
        ("ac1", "ax-mp", "cv ach"),
        ("ac", "syl", "all ac1"),
        # A choice function g; its range is the subfamily of indices.
        ("rg", "simprl", "", f"|- ( {R} -> g : c --> A )"),
        ("rall", "simprr", "",
         f"|- ( {R} -> A. y e. c {GY} = y )"),
        ("rgfn", "ffnd", "rg", f"|- ( {R} -> g Fn c )"),
        ("rqfn", "adantr", "qfn", f"|- ( {R} -> F Fn A )"),
        ("rgri", "frn", "", "|- ( g : c --> A -> ran g C_ A )"),
        ("rgr", "syl", "rg rgri"),
        ("gv", "vex", "", "|- g e. _V"),
        ("rgv", "rnex", "gv", "|- ran g e. _V"),
        ("elp", "elpw", "rgv", "|- ( ran g e. ~P A <-> ran g C_ A )"),
        ("rpw", "sylibr", "rgr elp"),
        ("fnr", "fnrndomg", "",
         "|- ( c e. _V -> ( g Fn c -> ran g ~<_ c ) )"),
        ("fnr1", "ax-mp", "cv fnr"),
        ("d1", "syl", "rgfn fnr1"),
        ("rcd", "adantr", "qcd", f"|- ( {R} -> c ~<_ _om )"),
        ("dt", "domtr", "",
         "|- ( ( ran g ~<_ c /\\ c ~<_ _om ) -> ran g ~<_ _om )"),
        ("d2", "syl2anc", "d1 rcd dt"),
        ("rff", "adantr", "qf", f"|- ( {R} -> F : A --> J )"),
        ("ffi", "ffun", "", "|- ( F : A --> J -> Fun F )"),
        ("rfun", "syl", "rff ffi"),
        ("w1", "funiunfv", "", f"|- ( Fun F -> {IG} = {IM} )"),
        ("w1s", "syl", "rfun w1"),
        ("w2", "funiunfv", "", f"|- ( Fun F -> {UA} = U. ( F \" A ) )"),
        ("w2s", "syl", "rfun w2"),
        ("w3", "fnima", "", "|- ( F Fn A -> ( F \" A ) = ran F )"),
        ("w3s", "syl", "rqfn w3"),
        ("w4", "unieqd", "w3s", f"|- ( {R} -> U. ( F \" A ) = U. ran F )"),
        ("w5", "eqtrd", "w2s w4"),
        ("s1", "imassrn", "", "|- ( F \" ran g ) C_ ran F"),
        ("s1u", "unissi", "s1"),
        ("s1r", "a1i", "s1u", f"|- ( {R} -> {IM} C_ U. ran F )"),
        ("v1", "fveq2", "", "|- ( y = w -> ( g ` y ) = ( g ` w ) )"),
        ("v2", "fveq2d", "v1", f"|- ( y = w -> {GY} = {GW} )"),
        ("v3", "id", "", "|- ( y = w -> y = w )"),
        ("v4", "eqeq12d", "v2 v3"),
        ("t1", "rspccva", "v4",
         f"|- ( ( A. y e. c {GY} = y /\\ w e. c ) -> {GW} = w )"),
        ("t1s", "sylan", "rall t1"),
        ("t2", "fnfvelrn", "",
         "|- ( ( g Fn c /\\ w e. c ) -> ( g ` w ) e. ran g )"),
        ("t2s", "sylan", "rgfn t2"),
        ("t3a", "adantr", "rqfn", f"|- ( {RW} -> F Fn A )"),
        ("t3b", "adantr", "rgr", f"|- ( {RW} -> ran g C_ A )"),
        ("t3", "fnfvima", "",
         f"|- ( ( F Fn A /\\ ran g C_ A /\\ ( g ` w ) e. ran g ) -> "
         f"{GW} e. ( F \" ran g ) )"),
        ("t3s", "syl3anc", "t3a t3b t2s t3"),
        ("t4", "eqeltrrd", "t1s t3s",
         f"|- ( {RW} -> w e. ( F \" ran g ) )"),
        ("t5", "ex", "t4"),
        ("s2", "ssrdv", "t5", f"|- ( {R} -> c C_ ( F \" ran g ) )"),
        ("s3", "uniss", "",
         f"|- ( c C_ ( F \" ran g ) -> U. c C_ {IM} )"),
        ("s3s", "syl", "s2 s3"),
        ("rcu", "adantr", "qcu", f"|- ( {R} -> U. c = U. ran F )"),
        ("s4", "eqsstrrd", "rcu s3s", f"|- ( {R} -> U. ran F C_ {IM} )"),
        ("s5", "eqssd", "s1r s4"),
        ("w6", "3eqtr4d", "s5 w1s w5", f"|- ( {R} -> {IG} = {UA} )"),
        ("cj", "jca", "d2 w6", f"|- ( {R} -> {WITH} )"),
        ("b1", "breq1", "",
         "|- ( x = ran g -> ( x ~<_ _om <-> ran g ~<_ _om ) )"),
        ("b2", "iuneq1", "",
         f"|- ( x = ran g -> U_ i e. x ( F ` i ) = {IG} )"),
        ("b3", "eqeq1d", "b2",
         f"|- ( x = ran g -> ( U_ i e. x ( F ` i ) = {UA} <-> "
         f"{IG} = {UA} ) )"),
        ("b4", "anbi12d", "b1 b3"),
        ("rc", "rspcev", "b4",
         f"|- ( ( ran g e. ~P A /\\ {WITH} ) -> {GOAL} )"),
        ("in2", "syl2anc", "rpw cj rc"),
        ("in1", "exlimddv", "ac in2", f"|- ( {Q} -> {GOAL} )"),
        ("qed", "rexlimddv", "u in1"),
    ],
)

ALL = [twondciunctb]
