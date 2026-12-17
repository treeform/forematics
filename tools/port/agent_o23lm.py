"""Module homomorphisms agreeing on two subspaces whose sum is the whole
module (Mathlib's Algebra.Module.Submodule.EqLocus).  Codisjointness of
two subspaces is written ` ( X .(+) Y ) = V ` ."""
AUTHOR = "opus"
EQL = "Mathlib.Algebra.Module.Submodule.EqLocus"

H2 = "( F e. ( S LMHom T ) /\\ G e. ( S LMHom T ) )"
P3 = (f"( {H2} /\\ ( X e. U /\\ Y e. U ) /\\ ( ( F |` X ) = ( G |` X ) "
      "/\\ ( F |` Y ) = ( G |` Y ) ) )")
PH = f"( {P3} /\\ ( X .(+) Y ) = V )"
XY = "( X .(+) Y )"

lmhmeqcodisj = dict(
    label="lmhmeqcodisj", lean="LinearMap.ext__on__codisjoint", module=EQL,
    text="Two module homomorphisms which agree on two subspaces whose sum is "
    "the whole module are equal.  Compare ~ lmhmeqlsm .",
    hyps=[("u", "|- U = ( LSubSp ` S )"), ("p", "|- .(+) = ( LSSum ` S )"),
          ("v", "|- V = ( Base ` S )")],
    concl=f"|- ( {PH} -> F = G )",
    steps=[
        ("a", "simpl", "", f"|- ( {PH} -> {P3} )"),
        ("e0", "lmhmeqlsm", "u p",
         f"|- ( {P3} -> ( F |` {XY} ) = ( G |` {XY} ) )"),
        ("e", "syl", "a e0"),
        ("s", "simpr", "", f"|- ( {PH} -> {XY} = V )"),
        ("rf", "reseq2d", "s", f"|- ( {PH} -> ( F |` {XY} ) = ( F |` V ) )"),
        ("rg", "reseq2d", "s", f"|- ( {PH} -> ( G |` {XY} ) = ( G |` V ) )"),
        ("w", "eqid", "", "|- ( Base ` T ) = ( Base ` T )"),
        ("f0", "simp1l", "", f"|- ( {P3} -> F e. ( S LMHom T ) )"),
        ("f1", "syl", "a f0"),
        ("f2", "lmhmf", "v w",
         "|- ( F e. ( S LMHom T ) -> F : V --> ( Base ` T ) )"),
        ("f3", "ffn", "", "|- ( F : V --> ( Base ` T ) -> F Fn V )"),
        ("f4", "fnresdm", "", "|- ( F Fn V -> ( F |` V ) = F )"),
        ("f5", "syl", "f2 f3"),
        ("f6", "syl", "f5 f4"),
        ("f", "syl", "f1 f6"),
        ("g0", "simp1r", "", f"|- ( {P3} -> G e. ( S LMHom T ) )"),
        ("g1", "syl", "a g0"),
        ("g2", "lmhmf", "v w",
         "|- ( G e. ( S LMHom T ) -> G : V --> ( Base ` T ) )"),
        ("g3", "ffn", "", "|- ( G : V --> ( Base ` T ) -> G Fn V )"),
        ("g4", "fnresdm", "", "|- ( G Fn V -> ( G |` V ) = G )"),
        ("g5", "syl", "g2 g3"),
        ("g6", "syl", "g5 g4"),
        ("g", "syl", "g1 g6"),
        ("e1", "3eqtr3d", "e rf rg"),
        ("qed", "3eqtr3d", "e1 f g"),
    ],
)

ALL = [lmhmeqcodisj]
