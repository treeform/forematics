"""Natural isomorphisms: cancelling a component after a composite, and
functor images of isomorphisms, from Mathlib."""
from agent_natiso import (
    AUTHOR, NI, BD, HQ, HB, HN, HF, HG, HO, HX, HY, F1X, G1X, ISOH, co,
    eqid, cats, compiso, functor, dvx,
)

F1Y, G1Y = "( ( 1st ` F ) ` Y )", "( ( 1st ` G ) ` Y )"
AX, AY = "( A ` X )", "( A ` Y )"
FR = "( ( X ( 2nd ` F ) Y ) ` R )"
GR = "( ( X ( 2nd ` G ) Y ) ` R )"
HD = "( Hom ` D )"


def lhs(k, y, r):
    """Returns ` r ` then ` k ` then the component ` ( A ` X ) ` ."""
    return co(co(AX, y, F1X, G1X, k), "W", y, G1X, r)


fucisolcan2 = dict(
    label="fucisolcan2",
    lean="CategoryTheory.NatIso.cancel__natIso__hom__right__assoc",
    module=NI,
    text="A component of an isomorphism of functors can be cancelled on the "
    "left of a composite.  Compare ~ fucisolcan .",
    hyps=ISOH[:-1] + [
        ("w", f"|- ( ph -> W e. {BD} )"),
        ("y", f"|- ( ph -> Y e. {BD} )"),
        ("z", f"|- ( ph -> Z e. {BD} )"),
        ("r", "|- ( ph -> R e. ( W H Y ) )"),
        ("k", f"|- ( ph -> K e. ( Y H {F1X} ) )"),
        ("s", "|- ( ph -> S e. ( W H Z ) )"),
        ("l", f"|- ( ph -> L e. ( Z H {F1X} ) )"),
    ],
    concl=f"|- ( ph -> ( {lhs('K', 'Y', 'R')} = {lhs('L', 'Z', 'S')} <-> "
    f"{co('K', 'W', 'Y', F1X, 'R')} = {co('L', 'W', 'Z', F1X, 'S')} ) )",
    steps=compiso() + [
        ("ih", "isohom", "eD h j dc Fx Gx"),
        ("axh", "sseldd", "ih ax"),
        ("kr", "catcocl", "eD h o dc w y Fx r k"),
        ("ls", "catcocl", "eD h o dc w z Fx s l"),
        ("a1", "catass", "eD h o dc w y Fx r k Gx axh"),
        ("a2", "catass", "eD h o dc w z Fx s l Gx axh"),
        ("e", "eqeq12d", "a1 a2"),
        ("cn", "fucisolcan", "q b n f g i j h o a x w kr ls"),
        ("qed", "bitrd", "e cn"),
    ],
)


def compisoat(o):
    """Returns steps for ` ( A ` o ) e. ( F1o J G1o ) ` as ` a{o} ` ."""
    rel = "( ( ( 1st ` F ) ` x ) J ( ( 1st ` G ) ` x ) )"
    f1 = f"( ( 1st ` F ) ` {o} )"
    g1 = f"( ( 1st ` G ) ` {o} )"
    p = o.lower()
    return [
        (f"{p}e1", "fveq2", "", f"|- ( x = {o} -> ( A ` x ) = ( A ` {o} ) )"),
        (f"{p}e2", "fveq2", "",
         f"|- ( x = {o} -> ( ( 1st ` F ) ` x ) = {f1} )"),
        (f"{p}e3", "fveq2", "",
         f"|- ( x = {o} -> ( ( 1st ` G ) ` x ) = {g1} )"),
        (f"{p}e4", "oveq12d", f"{p}e2 {p}e3",
         f"|- ( x = {o} -> {rel} = ( {f1} J {g1} ) )"),
        (f"{p}e5", "eleq12d", f"{p}e1 {p}e4"),
        (f"a{p}", "rspcdva", f"{p}e5 al {p}"),
    ]


fucisomap = dict(
    label="fucisomap", lean="CategoryTheory.NatIso.isIso__map__iff",
    module=NI,
    text="If two functors are isomorphic, one maps a morphism to an "
    "isomorphism if and only if the other does.  Compare ~ nati .",
    hyps=[HQ, HB, HN, HF, HG, ("i", "|- I = ( Iso ` Q )"),
          ("j", "|- J = ( Iso ` D )"), ("h", "|- H = ( Hom ` C )"), HO,
          ("a", "|- ( ph -> A e. ( F I G ) )"), HX, HY,
          ("r", "|- ( ph -> R e. ( X H Y ) )")],
    concl=f"|- ( ph -> ( {FR} e. ( {F1X} J {F1Y} ) <-> "
    f"{GR} e. ( {G1X} J {G1Y} ) ) )",
    steps=[
        ("fi", "fuciso", "q b n f g i j",
         "|- ( ph -> ( A e. ( F I G ) <-> ( A e. ( F N G ) /\\ "
         "A. x e. B ( A ` x ) e. ( ( ( 1st ` F ) ` x ) J "
         "( ( 1st ` G ) ` x ) ) ) ) )"),
        ("c", "mpbid", "a fi"),
        ("al", "simprd", "c"),
        ("an", "simpld", "c"),
        ("an2", "nat1st2nd", "n an"),
    ] + compisoat("X") + compisoat("Y") + cats() + [eqid("eD", BD),
                                                    eqid("eH", HD)]
    + functor("F", "f", "XY") + functor("G", "g", "XY") + [
        ("f2", "funcf2", "b h eH Fr x y"),
        ("frh", "ffvelcdmd", "f2 r"),
        ("g2", "funcf2", "b h eH Gr x y"),
        ("grh", "ffvelcdmd", "g2 r"),
        ("nt", "nati", "n an2 b h o x y r"),
        ("e", "eleq1d", "nt",
         f"|- ( ph -> ( {co(AY, F1X, F1Y, G1Y, FR)} e. ( {F1X} J {G1Y} ) "
         f"<-> {co(GR, F1X, G1X, G1Y, AX)} e. ( {F1X} J {G1Y} ) ) )"),
        ("b1", "isocoisob2", "eD eH o j dc Fx Fy Gy frh ay"),
        ("b2", "isocoisob1", "eD eH o j dc Fx Gx Gy ax grh"),
        ("qed", "3bitr3d", "e b1 b2"),
    ],
)

for t in (fucisolcan2, fucisomap):
    dvx(t)
fucisolcan2["dvlines"] += ["$d x S $.", "$d x W $."]

ALL = [fucisolcan2, fucisomap]
