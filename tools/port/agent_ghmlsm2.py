"""Images of subgroups under group homomorphisms and the quotient map
compared through subgroup sums, and preimages of joins.  Uses the helpers
of agent_ghmlsm.py."""
from agent_ghmlsm import (
    FH, HB, HK, HS, HY, NS, QB, QF, QH, QS, back, dvs, eqid, kersteps, pre,
)

AUTHOR = "opus"
KER = "Mathlib.Algebra.Group.Subgroup.Ker"
QDEFS = "Mathlib.GroupTheory.QuotientGroup.Defs"
SGS = "( SubGrp ` S )"
MRS = "( mrCls ` ( SubGrp ` S ) )"
SU = f"U e. {SGS}"
SV = f"V e. {SGS}"
P3 = f"( {FH} /\\ {SU} /\\ {SV} )"
W = "( V .(+) K )"

ghmimasslsm = dict(
    label="ghmimasslsm", lean="Subgroup.map__le__map__iff'", module=KER,
    text="The image of a subgroup under a group homomorphism is contained "
    "in the image of another subgroup iff the subgroup sum of the first "
    "with the kernel is contained in that of the second.  Compare "
    "~ ghmimass .",
    hyps=[HB, HY, HK, HS],
    concl=f"|- ( {P3} -> ( ( F \" U ) C_ ( F \" V ) <-> "
    f"( U .(+) K ) C_ {W} ) )",
    steps=[
        ("f", "simp1", "", f"|- ( {P3} -> {FH} )"),
        ("us", "simp2", "", f"|- ( {P3} -> {SU} )"),
        ("vs", "simp3", "", f"|- ( {P3} -> {SV} )"),
        ("ub0", "subgss", "b", f"|- ( {SU} -> U C_ B )"),
        ("ub", "syl", "us ub0"),
        ("vb0", "subgss", "b", f"|- ( {SV} -> V C_ B )"),
        ("vb", "syl", "vs vb0"),
        ("e0", "ghmimass", "b y k s",
         f"|- ( ( {FH} /\\ U C_ B /\\ V C_ B ) -> ( ( F \" U ) C_ "
         f"( F \" V ) <-> U C_ {W} ) )"),
        ("e", "syl3anc", "f ub vb e0"),
        *kersteps(P3),
        eqid("jj", MRS),
        ("m0", "lsmnsgmrc2", "s jj",
         f"|- ( ( {SV} /\\ K e. ( NrmSGrp ` S ) ) -> {W} = "
         f"( {MRS} ` ( V u. K ) ) )"),
        ("m", "syl2anc", "vs kn m0"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g", "syl", "f g0"),
        ("ac0", "subgacs", "b", f"|- ( S e. Grp -> {SGS} e. ( ACS ` B ) )"),
        ("ac", "syl", "g ac0"),
        ("mo", "acsmred", "ac"),
        ("vk", "unssd", "vb kb"),
        ("c0", "mrccl", "jj",
         f"|- ( ( {SGS} e. ( Moore ` B ) /\\ ( V u. K ) C_ B ) -> "
         f"( {MRS} ` ( V u. K ) ) e. {SGS} )"),
        ("c", "syl2anc", "mo vk c0"),
        ("wg", "eqeltrd", "m c"),
        ("kw0", "lsmub2", "s",
         f"|- ( ( {SV} /\\ K e. {SGS} ) -> K C_ {W} )"),
        ("kw", "syl2anc", "vs ks kw0"),
        ("bb", "biantrud", "kw",
         f"|- ( {P3} -> ( U C_ {W} <-> ( U C_ {W} /\\ K C_ {W} ) ) )"),
        ("l0", "lsmlub", "s",
         f"|- ( ( {SU} /\\ K e. {SGS} /\\ {W} e. {SGS} ) -> "
         f"( ( U C_ {W} /\\ K C_ {W} ) <-> ( U .(+) K ) C_ {W} ) )"),
        ("l", "syl3anc", "us ks wg l0"),
        ("qed", "3bitrd", "e bb l"),
    ],
)

C3 = f"( {NS} /\\ S C_ B /\\ T C_ B )"
FST = "( F \" S ) = ( F \" T )"
CE = f"( {C3} /\\ {pre('S')} = {pre('T')} )"
qusimaeq = dict(
    label="qusimaeq", lean="QuotientGroup.image__coe__inj", module=QDEFS,
    text="Two sets have the same image under the quotient map by a normal "
    "subgroup iff their subgroup sums with the normal subgroup are equal.  "
    "Compare ~ ghmimaeq .",
    hyps=[QB, QH, QF, QS],
    concl=f"|- ( {C3} -> ( {FST} <-> ( N .(+) S ) = ( N .(+) T ) ) )",
    steps=[
        ("ns", "simp1", "", f"|- ( {C3} -> {NS} )"),
        ("ss", "simp2", "", f"|- ( {C3} -> S C_ B )"),
        ("ts", "simp3", "", f"|- ( {C3} -> T C_ B )"),
        ("fh0", "qusghm", "b h f", f"|- ( {NS} -> F e. ( G GrpHom H ) )"),
        ("fh", "syl", "ns fh0"),
        eqid("bh", "( Base ` H )"),
        ("ff0", "ghmf", "b bh",
         "|- ( F e. ( G GrpHom H ) -> F : B --> ( Base ` H ) )"),
        ("ff", "syl", "fh ff0"),
        ("fun", "ffund", "ff"),
        *back("S", 1),
        *back("T", 2),
        ("i10", "imaeq2", "", f"|- ( {FST} -> {pre('S')} = {pre('T')} )"),
        ("i1", "a1i", "i10",
         f"|- ( {C3} -> ( {FST} -> {pre('S')} = {pre('T')} ) )"),
        ("a", "simpr", "", f"|- ( {CE} -> {pre('S')} = {pre('T')} )"),
        ("a2", "imaeq2d", "a",
         f"|- ( {CE} -> ( F \" {pre('S')} ) = ( F \" {pre('T')} ) )"),
        ("a3", "adantr", "r1",
         f"|- ( {CE} -> ( F \" {pre('S')} ) = ( F \" S ) )"),
        ("a4", "adantr", "r2",
         f"|- ( {CE} -> ( F \" {pre('T')} ) = ( F \" T ) )"),
        ("a5", "3eqtr3d", "a2 a3 a4"),
        ("i2", "ex", "a5"),
        ("bi", "impbid", "i1 i2"),
        ("tu0", "qusimapreima", "b h f s",
         f"|- ( ( {NS} /\\ S C_ B ) -> {pre('S')} = ( N .(+) S ) )"),
        ("tu", "syl2anc", "ns ss tu0"),
        ("tv0", "qusimapreima", "b h f s",
         f"|- ( ( {NS} /\\ T C_ B ) -> {pre('T')} = ( N .(+) T ) )"),
        ("tv", "syl2anc", "ns ts tv0"),
        ("e", "eqeq12d", "tu tv"),
        ("qed", "bitrd", "bi e"),
    ],
    dvlines=dvs(["x"], ["B", "F", "G", "H", "N", "S", "T", ".(+)"]),
)

BS = "( Base ` S )"
SGT = "( SubGrp ` T )"
KZ = "( `' F \" { ( 0g ` T ) } )"
PV = "( `' F \" V )"
PW = "( `' F \" W )"
PU = f"( {PV} u. {PW} )"
M = f"( J ` {PU} )"
LVW = "( L ` ( V u. W ) )"
CX = f"( ( {FH} /\\ ran F = C ) /\\ ( V e. {SGT} /\\ W e. {SGT} ) )"


def img(v, n):
    """Returns steps proving that F maps the preimage of ` v ` onto it."""
    p = f"( `' F \" {v} )"
    return [
        (f"n{n}0", "funimacnv", "",
         f"|- ( Fun F -> ( F \" {p} ) = ( {v} i^i ran F ) )"),
        (f"n{n}1", "syl", f"fun n{n}0"),
        (f"c{n}0", "subgss", "c", f"|- ( {v} e. {SGT} -> {v} C_ C )"),
        (f"c{n}", "syl", f"{v.lower()} c{n}0"),
        (f"r{n}", "sseqtrrd", f"c{n} rn"),
        (f"d{n}0", "dfss2", "",
         f"|- ( {v} C_ ran F <-> ( {v} i^i ran F ) = {v} )"),
        (f"d{n}", "sylib", f"r{n} d{n}0"),
        (f"n{n}", "eqtrd", f"n{n}1 d{n}"),
    ]


ghmpreimamrcun = dict(
    label="ghmpreimamrcun", lean="Subgroup.comap__sup__eq", module=KER,
    text="The preimage of the join of two subgroups under a surjective "
    "group homomorphism is the join of their preimages.  Compare "
    "~ ghmimamrcun .",
    hyps=[("c", "|- C = ( Base ` T )"),
          ("j", f"|- J = {MRS}"),
          ("l", "|- L = ( mrCls ` ( SubGrp ` T ) )")],
    concl=f"|- ( {CX} -> {M} = ( `' F \" {LVW} ) )",
    steps=[
        ("f", "simpll", "", f"|- ( {CX} -> {FH} )"),
        ("rn", "simplr", "", f"|- ( {CX} -> ran F = C )"),
        ("v", "simprl", "", f"|- ( {CX} -> V e. {SGT} )"),
        ("w", "simprr", "", f"|- ( {CX} -> W e. {SGT} )"),
        eqid("bb", BS), eqid("zz", "( 0g ` T )"), eqid("kk", KZ),
        eqid("ss", "( LSSum ` S )"),
        ("pv0", "ghmpreima", "",
         f"|- ( ( {FH} /\\ V e. {SGT} ) -> {PV} e. {SGS} )"),
        ("pv", "syl2anc", "f v pv0"),
        ("pw0", "ghmpreima", "",
         f"|- ( ( {FH} /\\ W e. {SGT} ) -> {PW} e. {SGS} )"),
        ("pw", "syl2anc", "f w pw0"),
        ("pvb0", "subgss", "bb", f"|- ( {PV} e. {SGS} -> {PV} C_ {BS} )"),
        ("pvb", "syl", "pv pvb0"),
        ("pwb0", "subgss", "bb", f"|- ( {PW} e. {SGS} -> {PW} C_ {BS} )"),
        ("pwb", "syl", "pw pwb0"),
        ("u", "unssd", "pvb pwb"),
        ("g0", "ghmgrp1", "", f"|- ( {FH} -> S e. Grp )"),
        ("g", "syl", "f g0"),
        ("ac0", "subgacs", "bb",
         f"|- ( S e. Grp -> {SGS} e. ( ACS ` {BS} ) )"),
        ("ac", "syl", "g ac0"),
        ("mo", "acsmred", "ac"),
        ("m0", "mrccl", "j",
         f"|- ( ( {SGS} e. ( Moore ` {BS} ) /\\ {PU} C_ {BS} ) -> "
         f"{M} e. {SGS} )"),
        ("m", "syl2anc", "mo u m0"),
        ("k0", "ghmkerss", "zz",
         f"|- ( ( {FH} /\\ V e. {SGT} ) -> {KZ} C_ {PV} )"),
        ("k1", "syl2anc", "f v k0"),
        ("k2i", "ssun1", "", f"|- {PV} C_ {PU}"),
        ("k2", "a1i", "k2i", f"|- ( {CX} -> {PV} C_ {PU} )"),
        ("k3", "mrcssidd", "mo j u"),
        ("k4", "sstrd", "k2 k3"),
        ("k5", "sstrd", "k1 k4"),
        ("i0", "ghmpreimaimaid", "bb zz kk ss",
         f"|- ( ( {FH} /\\ {M} e. {SGS} /\\ {KZ} C_ {M} ) -> "
         f"( `' F \" ( F \" {M} ) ) = {M} )"),
        ("i", "syl3anc", "f m k5 i0"),
        ("r0", "ghmimamrcun", "bb j l",
         f"|- ( ( {FH} /\\ {PV} C_ {BS} /\\ {PW} C_ {BS} ) -> "
         f"( F \" {M} ) = ( L ` ( ( F \" {PV} ) u. ( F \" {PW} ) ) ) )"),
        ("r", "syl3anc", "f pvb pwb r0"),
        ("ff0", "ghmf", "bb c", f"|- ( {FH} -> F : {BS} --> C )"),
        ("ff", "syl", "f ff0"),
        ("fun", "ffund", "ff"),
        *img("V", 1),
        *img("W", 2),
        ("un", "uneq12d", "n1 n2"),
        ("un2", "fveq2d", "un",
         f"|- ( {CX} -> ( L ` ( ( F \" {PV} ) u. ( F \" {PW} ) ) ) = "
         f"{LVW} )"),
        ("r2", "eqtrd", "r un2"),
        ("r3", "imaeq2d", "r2",
         f"|- ( {CX} -> ( `' F \" ( F \" {M} ) ) = ( `' F \" {LVW} ) )"),
        ("qed", "eqtr3d", "i r3"),
    ],
)

ALL = [ghmimasslsm, qusimaeq, ghmpreimamrcun]
