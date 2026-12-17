"""Functions restricted to sets, third pass (Mathlib's Data.Set.Function).
Conventions as in agent_o23fn.py: InjOn is ` Fun `' ( F |` A ) ` and BijOn
is ` ( F |` A ) : A -1-1-onto-> B ` ."""
AUTHOR = "opus"
FUN = "Mathlib.Data.Set.Function"

FX = "( F ` X )"
FA = "( F |` A )"
UX = "( A u. { X } )"
P1 = (f"( ( F Fn C /\\ X e. C ) /\\ ( {FA} : A -1-1-onto-> B /\\ "
      f"-. {FX} e. B ) )")
G1 = f"( {FA} u. {{ <. X , {FX} >. }} )"
f1oresunsn = dict(
    label="f1oresunsn", lean="Set.BijOn.insert", module=FUN,
    text="If a function is bijective from ` A ` onto ` B ` and its value at "
    "` X ` is not in ` B ` , then it is bijective from ` A ` with ` X ` "
    "added onto ` B ` with that value added.  Compare ~ f1ounsn .",
    hyps=[],
    concl=f"|- ( {P1} -> ( F |` {UX} ) : {UX} -1-1-onto-> "
    f"( B u. {{ {FX} }} ) )",
    steps=[
        ("fn", "simpll", "", f"|- ( {P1} -> F Fn C )"),
        ("x", "simplr", "", f"|- ( {P1} -> X e. C )"),
        ("bi", "simprl", "", f"|- ( {P1} -> {FA} : A -1-1-onto-> B )"),
        ("nb", "simprr", "", f"|- ( {P1} -> -. {FX} e. B )"),
        ("bf0", "f1of", "",
         f"|- ( {FA} : A -1-1-onto-> B -> {FA} : A --> B )"),
        ("bf", "syl", "bi bf0"),
        ("bfa", "adantr", "bf", f"|- ( ( {P1} /\\ X e. A ) -> {FA} : A --> B )"),
        ("xa", "simpr", "", f"|- ( ( {P1} /\\ X e. A ) -> X e. A )"),
        ("fv0", "ffvelcdm", "",
         f"|- ( ( {FA} : A --> B /\\ X e. A ) -> ( {FA} ` X ) e. B )"),
        ("fv", "syl2anc", "bfa xa fv0"),
        ("fr0", "fvres", "", f"|- ( X e. A -> ( {FA} ` X ) = {FX} )"),
        ("fr", "syl", "xa fr0"),
        ("fb", "eqeltrrd", "fr fv"),
        ("nba", "adantr", "nb", f"|- ( ( {P1} /\\ X e. A ) -> -. {FX} e. B )"),
        ("nxa", "pm2.65da", "fb nba"),
        ("nx0", "df-nel", "", "|- ( X e/ A <-> -. X e. A )"),
        ("nx", "sylibr", "nxa nx0"),
        ("ny0", "df-nel", "", f"|- ( {FX} e/ B <-> -. {FX} e. B )"),
        ("ny", "sylibr", "nb ny0"),
        ("fe", "fvexd", "", f"|- ( {P1} -> {FX} e. _V )"),
        ("ge", "eqid", "", f"|- {G1} = {G1}"),
        ("u0", "f1ounsn", "ge",
         f"|- ( ( {FA} : A -1-1-onto-> B /\\ ( X e. C /\\ {FX} e. _V ) /\\ "
         f"( X e/ A /\\ {FX} e/ B ) ) -> {G1} : {UX} -1-1-onto-> "
         f"( B u. {{ {FX} }} ) )"),
        ("xv", "jca", "x fe", f"|- ( {P1} -> ( X e. C /\\ {FX} e. _V ) )"),
        ("nn", "jca", "nx ny", f"|- ( {P1} -> ( X e/ A /\\ {FX} e/ B ) )"),
        ("u", "syl3anc", "bi xv nn u0"),
        ("rs", "resundi", "",
         f"|- ( F |` {UX} ) = ( {FA} u. ( F |` {{ X }} ) )"),
        ("sn0", "fnressn", "",
         f"|- ( ( F Fn C /\\ X e. C ) -> ( F |` {{ X }} ) = "
         f"{{ <. X , {FX} >. }} )"),
        ("sn", "syl2anc", "fn x sn0"),
        ("un", "uneq2d", "sn",
         f"|- ( {P1} -> ( {FA} u. ( F |` {{ X }} ) ) = {G1} )"),
        ("eq", "eqtrid", "rs un"),
        ("eb", "f1oeq1d", "eq",
         f"|- ( {P1} -> ( ( F |` {UX} ) : {UX} -1-1-onto-> "
         f"( B u. {{ {FX} }} ) <-> {G1} : {UX} -1-1-onto-> "
         f"( B u. {{ {FX} }} ) ) )"),
        ("qed", "mpbird", "u eb"),
    ],
)

P2 = "( F Fn C /\\ A e. C /\\ B e. C )"
FP = "( F |` { A , B } )"
FAv = "( F ` A )"
FBv = "( F ` B )"
OA = f"<. A , {FAv} >."
OB = f"<. B , {FBv} >."
PR = f"{{ {OA} , {OB} }}"
H2 = f"( {FAv} = {FBv} -> A = B )"
Q2 = f"( {P2} /\\ {H2} )"
R2 = f"( {Q2} /\\ {FAv} = {FBv} )"
W2 = f"( {P2} /\\ Fun `' {FP} )"
funcnvrespr = dict(
    label="funcnvrespr", lean="Set.injOn__pair", module=FUN,
    text="A function is one-to-one on a pair if and only if equal values at "
    "its two elements force the elements to be equal.  Compare "
    "~ funcnvpr .",
    hyps=[],
    concl=f"|- ( {P2} -> ( Fun `' {FP} <-> {H2} ) )",
    steps=[
        ("fn", "simp1", "", f"|- ( {P2} -> F Fn C )"),
        ("a", "simp2", "", f"|- ( {P2} -> A e. C )"),
        ("b", "simp3", "", f"|- ( {P2} -> B e. C )"),
        ("r1", "df-pr", "", "|- { A , B } = ( { A } u. { B } )"),
        ("r2", "reseq2i", "r1",
         f"|- {FP} = ( F |` ( {{ A }} u. {{ B }} ) )"),
        ("r3", "resundi", "",
         "|- ( F |` ( { A } u. { B } ) ) = "
         "( ( F |` { A } ) u. ( F |` { B } ) )"),
        ("sa0", "fnressn", "",
         f"|- ( ( F Fn C /\\ A e. C ) -> ( F |` {{ A }} ) = {{ {OA} }} )"),
        ("sa", "syl2anc", "fn a sa0"),
        ("sb0", "fnressn", "",
         f"|- ( ( F Fn C /\\ B e. C ) -> ( F |` {{ B }} ) = {{ {OB} }} )"),
        ("sb", "syl2anc", "fn b sb0"),
        ("u", "uneq12d", "sa sb",
         f"|- ( {P2} -> ( ( F |` {{ A }} ) u. ( F |` {{ B }} ) ) = "
         f"( {{ {OA} }} u. {{ {OB} }} ) )"),
        ("dp", "df-pr", "", f"|- {PR} = ( {{ {OA} }} u. {{ {OB} }} )"),
        ("u2", "eqtr4di", "u dp",
         f"|- ( {P2} -> ( ( F |` {{ A }} ) u. ( F |` {{ B }} ) ) = {PR} )"),
        ("r4", "eqtrid", "r3 u2",
         f"|- ( {P2} -> ( F |` ( {{ A }} u. {{ B }} ) ) = {PR} )"),
        ("rp", "eqtrid", "r2 r4", f"|- ( {P2} -> {FP} = {PR} )"),
        ("cv", "cnveqd", "rp"),
        ("fq", "funeqd", "cv",
         f"|- ( {P2} -> ( Fun `' {FP} <-> Fun `' {PR} ) )"),
        # Forward direction.
        ("wf", "simpl1", "", f"|- ( {W2} -> F Fn C )"),
        ("wa", "simpl2", "", f"|- ( {W2} -> A e. C )"),
        ("wb", "simpl3", "", f"|- ( {W2} -> B e. C )"),
        ("ws", "prssd", "wa wb", f"|- ( {W2} -> {{ A , B }} C_ C )"),
        ("wu", "simpr", "", f"|- ( {W2} -> Fun `' {FP} )"),
        ("o0", "fncnvresf1o", "",
         f"|- ( ( F Fn C /\\ {{ A , B }} C_ C /\\ Fun `' {FP} ) -> "
         f"{FP} : {{ A , B }} -1-1-onto-> ( F \" {{ A , B }} ) )"),
        ("o", "syl3anc", "wf ws wu o0"),
        ("o1", "f1of1", "",
         f"|- ( {FP} : {{ A , B }} -1-1-onto-> ( F \" {{ A , B }} ) -> "
         f"{FP} : {{ A , B }} -1-1-> ( F \" {{ A , B }} ) )"),
        ("f1", "syl", "o o1"),
        ("pa0", "prid1g", "", "|- ( A e. C -> A e. { A , B } )"),
        ("pa", "syl", "wa pa0"),
        ("pb0", "prid2g", "", "|- ( B e. C -> B e. { A , B } )"),
        ("pb", "syl", "wb pb0"),
        ("pab", "jca", "pa pb",
         f"|- ( {W2} -> ( A e. {{ A , B }} /\\ B e. {{ A , B }} ) )"),
        ("fq0", "f1fveq", "",
         f"|- ( ( {FP} : {{ A , B }} -1-1-> ( F \" {{ A , B }} ) /\\ "
         "( A e. { A , B } /\\ B e. { A , B } ) ) -> "
         f"( ( {FP} ` A ) = ( {FP} ` B ) <-> A = B ) )"),
        ("fq1", "syl2anc", "f1 pab fq0"),
        ("va0", "fvres", "", f"|- ( A e. {{ A , B }} -> ( {FP} ` A ) = {FAv} )"),
        ("va", "syl", "pa va0"),
        ("vb0", "fvres", "", f"|- ( B e. {{ A , B }} -> ( {FP} ` B ) = {FBv} )"),
        ("vb", "syl", "pb vb0"),
        ("ve", "eqeq12d", "va vb",
         f"|- ( {W2} -> ( ( {FP} ` A ) = ( {FP} ` B ) <-> "
         f"{FAv} = {FBv} ) )"),
        ("fq2", "bitr3d", "ve fq1",
         f"|- ( {W2} -> ( {FAv} = {FBv} <-> A = B ) )"),
        ("fw0", "biimpd", "fq2"),
        ("fw", "ex", "fw0", f"|- ( {P2} -> ( Fun `' {FP} -> {H2} ) )"),
        # Backward direction.
        ("n1", "funcnvpr", "",
         f"|- ( {FAv} =/= {FBv} -> Fun `' {PR} )"),
        ("n2", "a1i", "n1",
         f"|- ( {Q2} -> ( {FAv} =/= {FBv} -> Fun `' {PR} ) )"),
        ("eq", "simpr", "", f"|- ( {R2} -> {FAv} = {FBv} )"),
        ("hh", "simplr", "", f"|- ( {R2} -> {H2} )"),
        ("ab", "mpd", "eq hh"),
        ("ba", "eqcomd", "ab", f"|- ( {R2} -> B = A )"),
        ("fba", "eqcomd", "eq", f"|- ( {R2} -> {FBv} = {FAv} )"),
        ("op0", "opeq12", "",
         f"|- ( ( B = A /\\ {FBv} = {FAv} ) -> {OB} = {OA} )"),
        ("op", "syl2anc", "ba fba op0"),
        ("pq", "preq2d", "op",
         f"|- ( {R2} -> {PR} = {{ {OA} , {OA} }} )"),
        ("ds", "dfsn2", "", f"|- {{ {OA} }} = {{ {OA} , {OA} }}"),
        ("ps", "eqtr4di", "pq ds", f"|- ( {R2} -> {PR} = {{ {OA} }} )"),
        ("pc", "cnveqd", "ps"),
        ("pf", "funeqd", "pc",
         f"|- ( {R2} -> ( Fun `' {PR} <-> Fun `' {{ {OA} }} ) )"),
        ("cs", "funcnvsn", "", f"|- Fun `' {{ {OA} }}"),
        ("e1", "mpbiri", "cs pf"),
        ("e2", "ex", "e1",
         f"|- ( {Q2} -> ( {FAv} = {FBv} -> Fun `' {PR} ) )"),
        ("e3", "pm2.61dne", "e2 n2", f"|- ( {Q2} -> Fun `' {PR} )"),
        ("fqq", "adantr", "fq",
         f"|- ( {Q2} -> ( Fun `' {FP} <-> Fun `' {PR} ) )"),
        ("e4", "mpbird", "e3 fqq"),
        ("bw", "ex", "e4", f"|- ( {P2} -> ( {H2} -> Fun `' {FP} ) )"),
        ("qed", "impbid", "fw bw"),
    ],
)

ALL = [f1oresunsn, funcnvrespr]
