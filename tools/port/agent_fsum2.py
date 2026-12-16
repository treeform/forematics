"""Finite sums of real numbers: sign bounds, sums over subsets and a
positive term in a sum that vanishes.  Uses the helpers of agent_fsum.py."""
from agent_fsum import AND, DV, HA, HBR, KA, SUM, sg, zsteps

AUTHOR = "opus"
OGFIN = "Mathlib.Algebra.Order.BigOperators.Group.Finset"
ORFIN = "Mathlib.Algebra.Order.BigOperators.Ring.Finset"

S = SUM
SB = sg(S, "A", "B")

fsumle0 = dict(
    label="fsumle0", lean="Finset.sum__nonpos", module=OGFIN,
    text="A finite sum of nonpositive real numbers is nonpositive.  "
    "Compare ~ fsumge0 .",
    dvlines=DV,
    hyps=[HA, HBR, ("l", f"|- ( {KA} -> B <_ 0 )")],
    concl=f"|- ( ph -> {SB} <_ 0 )",
    steps=[
        ("zr", "0red", "", f"|- ( {KA} -> 0 e. RR )"),
        ("le", "fsumle", "a b zr l",
         f"|- ( ph -> {SB} <_ {sg(S, 'A', '0')} )"),
    ] + zsteps(S, "zz", "ph", "A", "a") + [
        ("qed", "breqtrd", "le zz"),
    ],
)

D = "( A \\ C )"
SC, SD = sg(S, "C", "B"), sg(S, D, "B")
fsumltss = dict(
    label="fsumltss", lean="Finset.sum__lt__sum__of__subset", module=OGFIN,
    text="A finite sum over a subset is less than the sum over the whole "
    "set if the terms outside the subset are nonnegative and one of them "
    "is positive.  Compare ~ fsumless .",
    dvlines=DV + ["$d k C $."],
    hyps=[HA, HBR, ("s", "|- ( ph -> C C_ A )"),
          ("n", f"|- ( ( ph {AND} k e. {D} ) -> 0 <_ B )"),
          ("e", f"|- ( ph -> E. k e. {D} 0 < B )")],
    concl=f"|- ( ph -> {SC} < {SB} )",
    steps=[
        ("bc", "recnd", "b"),
        ("x", "fsumdif", "s a bc"),
        ("dfi", "diffi", "", f"|- ( A e. Fin -> {D} e. Fin )"),
        ("dfi2", "syl", "a dfi"),
        ("ds", "difssd", "", f"|- ( ph -> {D} C_ A )"),
        ("dk", "sselda", "ds", f"|- ( ( ph {AND} k e. {D} ) -> k e. A )"),
        ("bd", "syldan", "dk b"),
        ("g", "fsumgt0", "dfi2 bd n e"),
        ("af", "ssfid", "a s"),
        ("ck", "sselda", "s", f"|- ( ( ph {AND} k e. C ) -> k e. A )"),
        ("bcr", "syldan", "ck b"),
        ("sc", "fsumrecl", "af bcr"),
        ("sd", "fsumrecl", "dfi2 bd"),
        ("l", "ltaddpos2d", "sd sc"),
        ("l2", "mpbid", "g l"),
        ("qed", "breqtrd", "l2 x"),
    ],
)

MS = "( B x. B )"
fsummulself0 = dict(
    label="fsummulself0", lean="Finset.sum__mul__self__eq__zero__iff",
    module=ORFIN,
    text="A finite sum of products of real numbers with themselves is zero "
    "exactly when every term is zero.  Compare ~ fsumsqeq0 .",
    dvlines=DV,
    hyps=[HA, HBR],
    concl=f"|- ( ph -> ( {sg(S, 'A', MS)} = 0 <-> A. k e. A B = 0 ) )",
    steps=[
        ("bc", "recnd", "b"),
        ("e", "sqvald", "bc"),
        ("e2", "eqcomd", "e"),
        ("s", "sumeq2dv", "e2"),
        ("s2", "eqeq1d", "s", f"|- ( ph -> ( {sg(S, 'A', MS)} = 0 <-> "
         f"{sg(S, 'A', '( B ^ 2 )')} = 0 ) )"),
        ("f", "fsumsqeq0", "a b"),
        ("qed", "bitrd", "s2 f"),
    ],
)

T = "if ( 0 < B , 0 , -u B )"
ST = sg(S, "A", T)
W = "A. k e. A -. 0 < B"
PW = f"( ph {AND} {W} )"
Y1 = f"( {KA} {AND} 0 < B )"
Y2 = f"( {KA} {AND} -. 0 < B )"
V = f"( -. 0 < B {AND} {T} = 0 )"
KV = f"( {KA} {AND} {V} )"
fsumposex = dict(
    label="fsumposex",
    lean="Finset.exists__pos__of__sum__zero__of__exists__nonzero",
    module=OGFIN,
    text="If a finite sum of real numbers is zero and one of its terms is "
    "nonzero, then one of its terms is positive.",
    dvlines=DV,
    hyps=[HA, HBR, ("z", f"|- ( ph -> {SB} = 0 )"),
          ("e", "|- ( ph -> E. k e. A B =/= 0 )")],
    concl="|- ( ph -> E. k e. A 0 < B )",
    steps=[
        ("zr", "0red", "", f"|- ( {KA} -> 0 e. RR )"),
        ("nb", "renegcld", "b"),
        ("tr", "ifcld", "zr nb", f"|- ( {KA} -> {T} e. RR )"),
        ("y1", "simpr", "", f"|- ( {Y1} -> 0 < B )"),
        ("y2", "iftrued", "y1", f"|- ( {Y1} -> {T} = 0 )"),
        ("y3i", "0le0", ""),
        ("y3", "a1i", "y3i", f"|- ( {Y1} -> 0 <_ 0 )"),
        ("y4", "breqtrrd", "y3 y2"),
        ("w1", "simpr", "", f"|- ( {Y2} -> -. 0 < B )"),
        ("w2", "iffalsed", "w1", f"|- ( {Y2} -> {T} = -u B )"),
        ("wb", "adantr", "b", f"|- ( {Y2} -> B e. RR )"),
        ("wz", "0red", "", f"|- ( {Y2} -> 0 e. RR )"),
        ("w3", "lenltd", "wb wz"),
        ("w4", "mpbird", "w1 w3"),
        ("w5", "le0neg1d", "wb"),
        ("w6", "mpbid", "w4 w5"),
        ("w7", "breqtrrd", "w6 w2"),
        ("tg", "pm2.61dan", "y4 w7"),
        ("f0", "fsum00", "a tr tg",
         f"|- ( ph -> ( {ST} = 0 <-> A. k e. A {T} = 0 ) )"),
        ("i1", "iffalse", "", f"|- ( -. 0 < B -> {T} = -u B )"),
        ("i2", "ralimi", "i1", f"|- ( {W} -> A. k e. A {T} = -u B )"),
        ("i3", "sumeq2", "",
         f"|- ( A. k e. A {T} = -u B -> {ST} = {sg(S, 'A', '-u B')} )"),
        ("i4", "syl", "i2 i3"),
        ("bc", "recnd", "b"),
        ("n1", "fsumneg", "a bc"),
        ("n2", "negeqd", "z", f"|- ( ph -> -u {SB} = -u 0 )"),
        ("n3", "eqtrd", "n1 n2"),
        ("n4", "neg0", ""),
        ("n5", "eqtrdi", "n3 n4"),
        ("j1", "adantl", "i4",
         f"|- ( {PW} -> {ST} = {sg(S, 'A', '-u B')} )"),
        ("j2", "adantr", "n5",
         f"|- ( {PW} -> {sg(S, 'A', '-u B')} = 0 )"),
        ("j3", "eqtrd", "j1 j2"),
        ("j4", "adantr", "f0",
         f"|- ( {PW} -> ( {ST} = 0 <-> A. k e. A {T} = 0 ) )"),
        ("j5", "mpbid", "j3 j4"),
        ("j6", "simpr", "", f"|- ( {PW} -> {W} )"),
        ("j7", "jca", "j6 j5"),
        ("rr", "r19.26", "",
         f"|- ( A. k e. A {V} <-> ( {W} {AND} A. k e. A {T} = 0 ) )"),
        ("j8", "sylibr", "j7 rr"),
        ("v1", "simprl", "", f"|- ( {KV} -> -. 0 < B )"),
        ("v2", "iffalsed", "v1", f"|- ( {KV} -> {T} = -u B )"),
        ("v3", "simprr", "", f"|- ( {KV} -> {T} = 0 )"),
        ("v4", "eqtr3d", "v2 v3"),
        ("vb", "adantr", "bc", f"|- ( {KV} -> B e. CC )"),
        ("v5", "negeq0d", "vb"),
        ("v6", "mpbird", "v4 v5"),
        ("v7", "ex", "v6"),
        ("v8", "ralimdva", "v7",
         f"|- ( ph -> ( A. k e. A {V} -> A. k e. A B = 0 ) )"),
        ("j9", "adantr", "v8",
         f"|- ( {PW} -> ( A. k e. A {V} -> A. k e. A B = 0 ) )"),
        ("j10", "mpd", "j8 j9"),
        ("j11", "ex", "j10"),
        ("m1", "df-ne", "", "|- ( B =/= 0 <-> -. B = 0 )"),
        ("m2", "rexbii", "m1",
         "|- ( E. k e. A B =/= 0 <-> E. k e. A -. B = 0 )"),
        ("m3", "rexnal", "",
         "|- ( E. k e. A -. B = 0 <-> -. A. k e. A B = 0 )"),
        ("m4", "bitri", "m2 m3"),
        ("m5", "sylib", "e m4"),
        ("m6", "mtod", "m5 j11"),
        ("dr", "dfrex2", "",
         f"|- ( E. k e. A 0 < B <-> -. {W} )"),
        ("qed", "sylibr", "m6 dr"),
    ],
)

ALL = [fsumle0, fsumltss, fsummulself0, fsumposex]
