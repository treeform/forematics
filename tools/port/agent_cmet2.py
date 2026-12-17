"""Complete subsets of complete metric spaces, from Mathlib."""
AUTHOR = "opus"
UC = "Mathlib.Topology.UniformSpace.Cauchy"
CM = "D e. ( CMet ` X )"
J = ("j", "|- J = ( MetOpen ` D )")
RA = "( D |` ( A X. A ) )"
RB = "( D |` ( B X. B ) )"
AB = "( A u. B )"
RU = f"( D |` ( {AB} X. {AB} ) )"
P1 = f"( {CM} /\\ {RA} e. ( CMet ` A ) /\\ {RB} e. ( CMet ` B ) )"

cmetun = dict(
    label="cmetun", lean="IsComplete.union", module=UC,
    text="The union of two complete subsets of a complete metric space is "
    "complete.  Mathlib states this for any uniform space.",
    hyps=[J],
    concl=f"|- ( {P1} -> {RU} e. ( CMet ` {AB} ) )",
    steps=[
        ("c", "simp1", "", f"|- ( {P1} -> {CM} )"),
        ("ca", "simp2", "", f"|- ( {P1} -> {RA} e. ( CMet ` A ) )"),
        ("cb", "simp3", "", f"|- ( {P1} -> {RB} e. ( CMet ` B ) )"),
        ("sa", "cmetss", "j", f"|- ( {CM} -> ( {RA} e. ( CMet ` A ) <-> "
         "A e. ( Clsd ` J ) ) )"),
        ("sa2", "syl", "c sa"),
        ("ac", "mpbid", "ca sa2"),
        ("sb", "cmetss", "j", f"|- ( {CM} -> ( {RB} e. ( CMet ` B ) <-> "
         "B e. ( Clsd ` J ) ) )"),
        ("sb2", "syl", "c sb"),
        ("bc", "mpbid", "cb sb2"),
        ("un", "uncld", "", "|- ( ( A e. ( Clsd ` J ) /\\ "
         f"B e. ( Clsd ` J ) ) -> {AB} e. ( Clsd ` J ) )"),
        ("u2", "syl2anc", "ac bc un"),
        ("su", "cmetss", "j", f"|- ( {CM} -> ( {RU} e. ( CMet ` {AB} ) <-> "
         f"{AB} e. ( Clsd ` J ) ) )"),
        ("su2", "syl", "c su"),
        ("qed", "mpbird", "u2 su2"),
    ],
)

RX = "( D |` ( X X. X ) )"

cmetres = dict(
    label="cmetres", lean="isComplete__univ", module=UC,
    text="A complete metric space is a complete subset of itself.",
    hyps=[J],
    concl=f"|- ( {CM} -> {RX} e. ( CMet ` X ) )",
    steps=[
        ("s", "cmetss", "j", f"|- ( {CM} -> ( {RX} e. ( CMet ` X ) <-> "
         "X e. ( Clsd ` J ) ) )"),
        ("m", "cmetmet", "", f"|- ( {CM} -> D e. ( Met ` X ) )"),
        ("x", "metxmet", "", "|- ( D e. ( Met ` X ) -> "
         "D e. ( *Met ` X ) )"),
        ("x2", "syl", "m x"),
        ("t", "mopntop", "j", "|- ( D e. ( *Met ` X ) -> J e. Top )"),
        ("t2", "syl", "x2 t"),
        ("eu", "eqid", "", "|- U. J = U. J"),
        ("tc", "topcld", "eu", "|- ( J e. Top -> U. J e. ( Clsd ` J ) )"),
        ("tc2", "syl", "t2 tc"),
        ("u", "mopnuni", "j", "|- ( D e. ( *Met ` X ) -> X = U. J )"),
        ("u2", "syl", "x2 u"),
        ("xc", "eqeltrd", "u2 tc2"),
        ("qed", "mpbird", "xc s"),
    ],
)

MK = "D e. ( Met ` X )"
RK = "( D |` ( K X. K ) )"
P3 = f"( {MK} /\\ K C_ X /\\ ( J |`t K ) e. Comp )"
MO = f"( MetOpen ` {RK} )"

cmpcmetss = dict(
    label="cmpcmetss", lean="IsCompact.isComplete", module=UC,
    text="A compact subset of a metric space is complete.  Compare "
    "~ cmpcmet .",
    hyps=[J],
    concl=f"|- ( {P3} -> {RK} e. ( CMet ` K ) )",
    steps=[
        ("m", "simp1", "", f"|- ( {P3} -> {MK} )"),
        ("k", "simp2", "", f"|- ( {P3} -> K C_ X )"),
        ("cp", "simp3", "", f"|- ( {P3} -> ( J |`t K ) e. Comp )"),
        ("mr", "metres2", "", f"|- ( ( {MK} /\\ K C_ X ) -> "
         f"{RK} e. ( Met ` K ) )"),
        ("mr2", "syl2anc", "m k mr"),
        ("xm", "metxmet", "", f"|- ( {MK} -> D e. ( *Met ` X ) )"),
        ("xm2", "syl", "m xm"),
        ("rid", "eqid", "", f"|- {RK} = {RK}"),
        ("mo", "eqid", "", f"|- {MO} = {MO}"),
        ("rt", "metrest", "rid j mo", "|- ( ( D e. ( *Met ` X ) /\\ "
         f"K C_ X ) -> ( J |`t K ) = {MO} )"),
        ("rt2", "syl2anc", "xm2 k rt"),
        ("co", "eqeltrrd", "rt2 cp"),
        ("qed", "cmpcmet", "mo mr2 co"),
    ],
)

ALL = [cmetun, cmetres, cmpcmetss]
