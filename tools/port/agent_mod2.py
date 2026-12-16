"""The modular law in distributive lattices, from Mathlib."""
AUTHOR = "opus"
NAMES = {
    "b": "|- B = ( Base ` K )",
    "l": "|- .<_ = ( le ` K )",
    "j": "|- .\\/ = ( join ` K )",
    "m": "|- ./\\ = ( meet ` K )",
}
D = "( K e. DLat /\\ ( X e. B /\\ Y e. B /\\ Z e. B ) )"
MODNOTE = (
    "Mathlib proves it in Mathlib.Order.ModularLattice for modular lattices, "
    "and a distributive lattice is modular there through an instance, so no "
    "Mathlib theorem states it for distributive lattices directly."
)


def thm(label, text, ante, concl, steps):
    """Packs one helper theorem about distributive lattices."""
    return dict(
        label=label, lean=None, module=None, text=text,
        hyps=[(c, NAMES[c]) for c in "bljm"],
        concl=f"|- ( {ante} -> {concl} )", steps=steps,
    )


def start(h):
    """Returns the first steps in the context of a distributive lattice."""
    dl = f"( {D} /\\ {h} )"
    return dl, [
        ("d", "simpll", "", f"|- ( {dl} -> K e. DLat )"),
        ("dl", "dlatl", "", "|- ( K e. DLat -> K e. Lat )"),
        ("k", "syl", "d dl"),
        ("x", "simplr1", "", f"|- ( {dl} -> X e. B )"),
        ("y", "simplr2", "", f"|- ( {dl} -> Y e. B )"),
        ("z", "simplr3", "", f"|- ( {dl} -> Z e. B )"),
        ("h", "simpr", "", f"|- ( {dl} -> {h} )"),
    ]


XY = "( X .\\/ Y )"
DL1, S1 = start("X .<_ Z")
dlatjmass = thm(
    "dlatjmass",
    "The modular law holds in a distributive lattice.  Compare ~ mod1ile , "
    "the weak direction that holds in every lattice.  This corresponds to "
    "the theorem sup__inf__assoc__of__le in Lean's Mathlib.  " + MODNOTE,
    D, f"( X .<_ Z -> ( X .\\/ ( Y ./\\ Z ) ) = ( {XY} ./\\ Z ) )",
    S1 + [
        ("xy0", "latjcl", "b j", f"|- ( ( K e. Lat /\\ X e. B /\\ Y e. B ) "
         f"-> {XY} e. B )"),
        ("xy", "syl3anc", "k x y xy0"),
        ("e1", "latmcom", "b m", f"|- ( ( K e. Lat /\\ {XY} e. B /\\ "
         f"Z e. B ) -> ( {XY} ./\\ Z ) = ( Z ./\\ {XY} ) )"),
        ("e1a", "syl3anc", "k xy z e1"),
        ("e2", "dlatmjdi", "b j m", f"|- ( ( K e. DLat /\\ ( Z e. B /\\ "
         f"X e. B /\\ Y e. B ) ) -> ( Z ./\\ {XY} ) = ( ( Z ./\\ X ) .\\/ "
         "( Z ./\\ Y ) ) )"),
        ("e2a", "syl13anc", "d z x y e2"),
        ("e3", "latleeqm2", "b l m", "|- ( ( K e. Lat /\\ X e. B /\\ "
         "Z e. B ) -> ( X .<_ Z <-> ( Z ./\\ X ) = X ) )"),
        ("e3a", "syl3anc", "k x z e3"),
        ("e3b", "mpbid", "h e3a"),
        ("e4", "latmcom", "b m", "|- ( ( K e. Lat /\\ Z e. B /\\ Y e. B ) "
         "-> ( Z ./\\ Y ) = ( Y ./\\ Z ) )"),
        ("e4a", "syl3anc", "k z y e4"),
        ("e5", "oveq12d", "e3b e4a", f"|- ( {DL1} -> ( ( Z ./\\ X ) .\\/ "
         "( Z ./\\ Y ) ) = ( X .\\/ ( Y ./\\ Z ) ) )"),
        ("e6", "3eqtrd", "e1a e2a e5"),
        ("e7", "eqcomd", "e6"),
        ("qed", "ex", "e7"),
    ],
)

DL2, S2 = start("Z .<_ X")
YZ = "( Y .\\/ Z )"
dlatmjass = thm(
    "dlatmjass",
    "The dual form of the modular law holds in a distributive lattice.  "
    "Compare ~ mod2ile , the weak direction that holds in every lattice, "
    "and ~ dlatjmass .  This corresponds to the theorem "
    "inf__sup__assoc__of__le in Lean's Mathlib.  " + MODNOTE,
    D, f"( Z .<_ X -> ( ( X ./\\ Y ) .\\/ Z ) = ( X ./\\ {YZ} ) )",
    S2 + [
        ("e1", "dlatmjdi", "b j m", f"|- ( {D} -> ( X ./\\ {YZ} ) = "
         "( ( X ./\\ Y ) .\\/ ( X ./\\ Z ) ) )"),
        ("e1a", "adantr", "e1", f"|- ( {DL2} -> ( X ./\\ {YZ} ) = "
         "( ( X ./\\ Y ) .\\/ ( X ./\\ Z ) ) )"),
        ("e2", "latleeqm2", "b l m", "|- ( ( K e. Lat /\\ Z e. B /\\ "
         "X e. B ) -> ( Z .<_ X <-> ( X ./\\ Z ) = Z ) )"),
        ("e2a", "syl3anc", "k z x e2"),
        ("e2b", "mpbid", "h e2a"),
        ("e3", "oveq2d", "e2b", f"|- ( {DL2} -> ( ( X ./\\ Y ) .\\/ "
         "( X ./\\ Z ) ) = ( ( X ./\\ Y ) .\\/ Z ) )"),
        ("e4", "eqtrd", "e1a e3"),
        ("e5", "eqcomd", "e4"),
        ("qed", "ex", "e5"),
    ],
)

XZ = "( X ./\\ Z )"
D3 = f"( K e. DLat /\\ ( {XZ} e. B /\\ Y e. B /\\ Z e. B ) )"
dlatmjmass = thm(
    "dlatmjmass",
    "In a distributive lattice, the join of two meets with a common element "
    "is the meet of that element with the join of the first meet and the "
    "other element.  This corresponds to the theorem "
    "IsModularLattice.inf__sup__inf__assoc in Lean's Mathlib.  " + MODNOTE,
    D, f"( {XZ} .\\/ ( Y ./\\ Z ) ) = ( ( {XZ} .\\/ Y ) ./\\ Z )",
    [
        ("d", "simpl", "", f"|- ( {D} -> K e. DLat )"),
        ("dl", "dlatl", "", "|- ( K e. DLat -> K e. Lat )"),
        ("k", "syl", "d dl"),
        ("x", "simpr1", "", f"|- ( {D} -> X e. B )"),
        ("y", "simpr2", "", f"|- ( {D} -> Y e. B )"),
        ("z", "simpr3", "", f"|- ( {D} -> Z e. B )"),
        ("xz0", "latmcl", "b m", f"|- ( ( K e. Lat /\\ X e. B /\\ Z e. B ) "
         f"-> {XZ} e. B )"),
        ("xz", "syl3anc", "k x z xz0"),
        ("a", "dlatjmass", "b l j m", f"|- ( {D3} -> ( {XZ} .<_ Z -> "
         f"( {XZ} .\\/ ( Y ./\\ Z ) ) = ( ( {XZ} .\\/ Y ) ./\\ Z ) ) )"),
        ("a1", "syl13anc", "d xz y z a"),
        ("le0", "latmle2", "b l m", f"|- ( ( K e. Lat /\\ X e. B /\\ "
         f"Z e. B ) -> {XZ} .<_ Z )"),
        ("le", "syl3anc", "k x z le0"),
        ("qed", "mpd", "le a1"),
    ],
)

ALL = [dlatjmass, dlatmjass, dlatmjmass]
