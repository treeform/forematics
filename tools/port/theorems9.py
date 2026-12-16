"""Ninth batch: greatest lower bounds of unions and singletons."""
from theorems import HB, HM
from theorems2 import use3, use13
from theorems6 import LE
from theorems7 import HG
from theorems8 import V3, cl, CBASIC, I3

UN = "( S u. T )"
GS, GT, GU = "( G ` S )", "( G ` T )", f"( G ` {UN} )"
M = f"( {GS} ./\\ {GT} )"
Y1 = f"( {V3} /\\ y e. S )"
Y2 = f"( {V3} /\\ y e. T )"


def case(n, sub, gsub, y, mle, strip):
    """Returns the steps showing the meet is below a member of a subset."""
    return [
        (n + "k", "adantr", "kl", f"|- ( {y} -> K e. Lat )"),
        (n + "m", "adantr", "mc", f"|- ( {y} -> {M} e. B )"),
        (n + "g", "adantr", "gc" if sub == "S" else "tc",
         f"|- ( {y} -> {gsub} e. B )"),
        (n + "y", "sselda", "s" if sub == "S" else "t",
         f"|- ( {y} -> y e. B )"),
        (n + "a", "adantr", mle, f"|- ( {y} -> {M} {LE} {gsub} )"),
        (n + "1", "clatglble", "b e g", f"|- ( ( K e. CLat /\\ {sub} C_ B "
         f"/\\ y e. {sub} ) -> {gsub} {LE} y )"),
        (n + "2", "3expa", n + "1"),
        (n + "3", strip, n + "2", f"|- ( {y} -> {gsub} {LE} y )"),
        (n + "4", "lattrd", f"b e {n}k {n}m {n}g {n}y {n}a {n}3"),
        (n, "ex", n + "4"),
    ]


clatglbun = dict(
    label="clatglbun", lean="sInf__union", module=CBASIC,
    text="The greatest lower bound of the union of two subsets of a "
    "complete lattice is the meet of their greatest lower bounds.  "
    "Dual of ~ lubun .",
    dv="B K S T G ./\\",
    hyps=[("b", HB), ("g", HG), ("m", HM)],
    concl=f"|- ( {V3} -> {GU} = {M} )",
    steps=[
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("k", "simp1", "", f"|- ( {V3} -> K e. CLat )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("s", "simp2", "", f"|- ( {V3} -> S C_ B )"),
        ("t", "simp3", "", f"|- ( {V3} -> T C_ B )"),
        ("un", "unssd", "s t"),
    ]
    + cl("gc", "clatglbcl", "b g", "G", "S", "k s")
    + cl("tc", "clatglbcl", "b g", "G", "T", "k t")
    + cl("uc", "clatglbcl", "b g", "G", UN, "k un")
    + [
        ("mci", "latmcl", "b m", f"|- ( ( K e. Lat /\\ {GS} e. B /\\ "
         f"{GT} e. B ) -> {M} e. B )"),
        ("mc", "syl3anc", "kl gc tc mci"),
        ("ss1", "ssun1", "", f"|- S C_ {UN}"),
        ("ss1d", "a1i", "ss1", f"|- ( {V3} -> S C_ {UN} )"),
        ("ai", "clatglbss", "b e g", f"|- ( ( K e. CLat /\\ {UN} C_ B /\\ "
         f"S C_ {UN} ) -> {GU} {LE} {GS} )"),
        ("a", "syl3anc", "k un ss1d ai"),
        ("ss2", "ssun2", "", f"|- T C_ {UN}"),
        ("ss2d", "a1i", "ss2", f"|- ( {V3} -> T C_ {UN} )"),
        ("ci", "clatglbss", "b e g", f"|- ( ( K e. CLat /\\ {UN} C_ B /\\ "
         f"T C_ {UN} ) -> {GU} {LE} {GT} )"),
        ("c", "syl3anc", "k un ss2d ci"),
    ]
    + use13("q", "latlem12", "b e m", "kl uc gc tc", GU, GS, GT,
            f"( ( {GU} {LE} {GS} /\\ {GU} {LE} {GT} ) <-> "
            f"{GU} {LE} {M} )")
    + [("d1", "mpbi2and", "a c q")]
    + use3("m1", "latmle1", "b e m", "kl gc tc", GS, GT,
           f"{M} {LE} {GS}")
    + use3("m2", "latmle2", "b e m", "kl gc tc", GS, GT,
           f"{M} {LE} {GT}")
    + case("p", "S", GS, Y1, "m1", "3adantl3")
    + case("r", "T", GT, Y2, "m2", "3adantl2")
    + [
        ("j", "jaod", "p r"),
        ("el", "elun", "", f"|- ( y e. {UN} <-> ( y e. S \\/ y e. T ) )"),
        ("bi", "biimtrid", "el j"),
        ("ra", "ralrimiv", "bi"),
        ("lgi", "clatleglb", "b e g", f"|- ( ( K e. CLat /\\ {M} e. B /\\ "
         f"{UN} C_ B ) -> ( {M} {LE} {GU} <-> A. y e. {UN} {M} {LE} y ) )"),
        ("lg", "syl3anc", "k mc un lgi"),
        ("d2", "mpbird", "ra lg"),
        ("qed", "latasymd", "b e kl uc mc d1 d2"),
    ],
)

A2 = "( K e. CLat /\\ X e. B )"
SN = "{ X }"
GX = f"( G ` {SN} )"
clatglbsn = dict(
    label="clatglbsn", lean=None, module=None,
    text="The greatest lower bound of a singleton in a complete lattice "
    "is its member.  Dual of ~ lubsn for complete lattices, needed by "
    "~ clatglbins .",
    dv="B K X G",
    hyps=[("b", HB), ("g", HG)],
    concl=f"|- ( {A2} -> {GX} = X )",
    steps=[
        ("e", "eqid", "", f"|- {LE} = {LE}"),
        ("k", "simpl", "", f"|- ( {A2} -> K e. CLat )"),
        ("x", "simpr", "", f"|- ( {A2} -> X e. B )"),
        ("cl", "clatl", "", "|- ( K e. CLat -> K e. Lat )"),
        ("kl", "syl", "k cl"),
        ("sn", "snssd", "x"),
    ]
    + cl("gc", "clatglbcl", "b g", "G", SN, "k sn")
    + [
        ("xi", "snidg", "", f"|- ( X e. B -> X e. {SN} )"),
        ("xin", "syl", "x xi"),
        ("ai", "clatglble", "b e g", f"|- ( ( K e. CLat /\\ {SN} C_ B /\\ "
         f"X e. {SN} ) -> {GX} {LE} X )"),
        ("a", "syl3anc", "k sn xin ai"),
        ("r1", "breq2", "", f"|- ( y = X -> ( X {LE} y <-> X {LE} X ) )"),
        ("r2", "ralsng", "r1", f"|- ( X e. B -> ( A. y e. {SN} X {LE} y "
         f"<-> X {LE} X ) )"),
        ("r3", "syl", "x r2"),
        ("rfi", "latref", "b e",
         f"|- ( ( K e. Lat /\\ X e. B ) -> X {LE} X )"),
        ("rf", "syl2anc", "kl x rfi"),
        ("r4", "mpbird", "rf r3"),
        ("lgi", "clatleglb", "b e g", f"|- ( ( K e. CLat /\\ X e. B /\\ "
         f"{SN} C_ B ) -> ( X {LE} {GX} <-> A. y e. {SN} X {LE} y ) )"),
        ("lg", "syl3anc", "k x sn lgi"),
        ("c", "mpbird", "r4 lg"),
        ("qed", "latasymd", "b e kl gc x a c"),
    ],
)

clatglbins = dict(
    label="clatglbins", lean="sInf__insert", module=CBASIC,
    text="The greatest lower bound of a subset of a complete lattice "
    "with one more element inserted is the meet of that element with "
    "the greatest lower bound of the subset.",
    hyps=[("b", HB), ("g", HG), ("m", HM)],
    concl=f"|- ( {I3} -> ( G ` ( {SN} u. S ) ) = ( X ./\\ {GS} ) )",
    steps=[
        ("k", "simp1", "", f"|- ( {I3} -> K e. CLat )"),
        ("x", "simp2", "", f"|- ( {I3} -> X e. B )"),
        ("s", "simp3", "", f"|- ( {I3} -> S C_ B )"),
        ("sn", "snssd", "x"),
        ("uni", "clatglbun", "b g m", f"|- ( ( K e. CLat /\\ {SN} C_ B /\\ "
         f"S C_ B ) -> ( G ` ( {SN} u. S ) ) = ( {GX} ./\\ {GS} ) )"),
        ("un", "syl3anc", "k sn s uni"),
        ("lsi", "clatglbsn", "b g", f"|- ( {A2} -> {GX} = X )"),
        ("ls", "syl2anc", "k x lsi"),
        ("o", "oveq1d", "ls", f"|- ( {I3} -> ( {GX} ./\\ {GS} ) = "
         f"( X ./\\ {GS} ) )"),
        ("qed", "eqtrd", "un o"),
    ],
)

ALL = [clatglbun, clatglbsn, clatglbins]
