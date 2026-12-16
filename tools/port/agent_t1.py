"""T_1 spaces, from Mathlib.Topology.Separation.Basic."""
AUTHOR = "opus"
SEP = "Mathlib.Topology.Separation.Basic"
HX = ("1", "|- X = U. J")


def thm(label, lean, text, ante, concl, steps, hyps=(), dv=None):
    """Packs one closed theorem."""
    t = dict(
        label=label, lean=lean, module=SEP, text=text, hyps=list(hyps),
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )
    if dv:
        t["dvlines"] = dv
    return t


H1 = "( J e. Fre /\\ A e. X )"
XA = "( X \\ { A } )"
t1difsn = thm(
    "t1difsn", "isOpen__compl__singleton",
    "In a T_1 space, the complement of a point is open.  Compare "
    "~ t1sncld .",
    H1, f"{XA} e. J",
    [
        ("c", "t1sncld", "1", f"|- ( {H1} -> {{ A }} e. ( Clsd ` J ) )"),
        ("oi", "cldopn", "1", f"|- ( {{ A }} e. ( Clsd ` J ) -> {XA} e. J )"),
        ("qed", "syl", "c oi"),
    ],
    hyps=[HX],
)

H2 = "( J e. Fre /\\ A e. X /\\ B e. X )"
NB = "( ( nei ` J ) ` { B } )"
C1 = f"( {H2} /\\ {XA} e. {NB} )"
C2 = f"( {H2} /\\ B =/= A )"
t1difsnnei = thm(
    "t1difsnnei", "compl__singleton__mem__nhds__iff",
    "In a T_1 space, the complement of a point is a neighborhood of every "
    "other point.  Compare ~ t1difsn .",
    H2, f"( {XA} e. {NB} <-> B =/= A )",
    [
        ("j", "simp1", "", f"|- ( {H2} -> J e. Fre )"),
        ("a", "simp2", "", f"|- ( {H2} -> A e. X )"),
        ("b", "simp3", "", f"|- ( {H2} -> B e. X )"),
        ("ti", "t1top", "", "|- ( J e. Fre -> J e. Top )"),
        ("t", "syl", "j ti"),
        ("el", "eldifsn", "", f"|- ( B e. {XA} <-> ( B e. X /\\ B =/= A ) )"),
        # A neighborhood of B contains B.
        ("t1", "adantr", "t", f"|- ( {C1} -> J e. Top )"),
        ("b1", "adantr", "b", f"|- ( {C1} -> B e. X )"),
        ("n", "simpr", "", f"|- ( {C1} -> {XA} e. {NB} )"),
        ("ssi", "ssnei", "", f"|- ( ( J e. Top /\\ {XA} e. {NB} ) -> "
         f"{{ B }} C_ {XA} )"),
        ("ss", "syl2anc", "t1 n ssi"),
        ("sgi", "snssg", "", f"|- ( B e. X -> ( B e. {XA} <-> "
         f"{{ B }} C_ {XA} ) )"),
        ("sg", "syl", "b1 sgi"),
        ("be", "mpbird", "ss sg"),
        ("bd", "sylib", "be el"),
        ("fw", "simprd", "bd"),
        # Conversely the complement is open and contains B.
        ("o", "t1difsn", "1", f"|- ( {H1} -> {XA} e. J )"),
        ("o2", "syl2anc", "j a o"),
        ("o3", "adantr", "o2", f"|- ( {C2} -> {XA} e. J )"),
        ("t2", "adantr", "t", f"|- ( {C2} -> J e. Top )"),
        ("b2", "adantr", "b", f"|- ( {C2} -> B e. X )"),
        ("ne", "simpr", "", f"|- ( {C2} -> B =/= A )"),
        ("ela", "a1i", "el", f"|- ( {C2} -> ( B e. {XA} <-> ( B e. X /\\ "
         "B =/= A ) ) )"),
        ("bx", "mpbir2and", "b2 ne ela"),
        ("nni", "opnneip", "", f"|- ( ( J e. Top /\\ {XA} e. J /\\ "
         f"B e. {XA} ) -> {XA} e. {NB} )"),
        ("bw", "syl3anc", "t2 o3 bx nni"),
        ("qed", "impbida", "fw bw"),
    ],
    hyps=[HX],
)

H3 = "( J e. Fre /\\ A e. X /\\ S e. ( Clsd ` J ) )"
t1snuncld = thm(
    "t1snuncld", "IsClosed.insert",
    "In a T_1 space, adding a point to a closed set gives a closed set.  "
    "Compare ~ t1sncld .",
    H3, "( { A } u. S ) e. ( Clsd ` J )",
    [
        ("j", "simp1", "", f"|- ( {H3} -> J e. Fre )"),
        ("a", "simp2", "", f"|- ( {H3} -> A e. X )"),
        ("s", "simp3", "", f"|- ( {H3} -> S e. ( Clsd ` J ) )"),
        ("ci", "t1sncld", "1", f"|- ( {H1} -> {{ A }} e. ( Clsd ` J ) )"),
        ("c", "syl2anc", "j a ci"),
        ("ui", "uncld", "", "|- ( ( { A } e. ( Clsd ` J ) /\\ S e. "
         "( Clsd ` J ) ) -> ( { A } u. S ) e. ( Clsd ` J ) )"),
        ("qed", "syl2anc", "c s ui"),
    ],
    hyps=[HX],
)

AO = "A. o e. J ( x e. o -> y e. o )"
EO = "E. o e. J ( x e. o /\\ -. y e. o )"
t1sepb = thm(
    "t1sepb", "t1Space__iff__exists__open",
    "A topology is T_1 iff for any two distinct points there is an open set "
    "containing the first but not the second.  Compare ~ ist1-2 and "
    "~ t1sep .",
    "J e. ( TopOn ` X )",
    f"( J e. Fre <-> A. x e. X A. y e. X ( x =/= y -> {EO} ) )",
    [
        ("i", "ist1-2", "", "|- ( J e. ( TopOn ` X ) -> ( J e. Fre <-> "
         f"A. x e. X A. y e. X ( {AO} -> x = y ) ) )"),
        ("s1", "con34b", "", f"|- ( ( {AO} -> x = y ) <-> ( -. x = y -> "
         f"-. {AO} ) )"),
        ("s2", "df-ne", "", "|- ( x =/= y <-> -. x = y )"),
        ("s3", "rexanali", "", f"|- ( {EO} <-> -. {AO} )"),
        ("s4", "imbi12i", "s2 s3"),
        ("s5", "bitr4i", "s1 s4"),
        ("s6", "2ralbii", "s5", f"|- ( A. x e. X A. y e. X ( {AO} -> "
         f"x = y ) <-> A. x e. X A. y e. X ( x =/= y -> {EO} ) )"),
        ("qed", "bitrdi", "i s6"),
    ],
    dv=["$d o x $.", "$d o y $.", "$d x y $.", "$d o J $.", "$d x J $.",
        "$d y J $.", "$d x X $.", "$d y X $.", "$d o X $."],
)

ALL = [t1difsn, t1difsnnei, t1snuncld, t1sepb]
