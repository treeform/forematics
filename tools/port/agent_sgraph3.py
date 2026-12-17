"""Simple graphs: the union of all incidence sets, from Mathlib."""
AUTHOR = "opus"
BASIC = "Mathlib.Combinatorics.SimpleGraph.Basic"
INC = "{ e e. E | v e. e }"
RAB = "{ e e. E | E. v e. V v e. e }"
C = "( G e. USGraph /\\ e e. E )"
VG = "( Vtx ` G )"
EX = "E. v e. V v e. e"

usgriunincset = dict(
    label="usgriunincset", lean="SimpleGraph.iUnion__incidenceSet",
    module=BASIC,
    text="Every edge of a simple graph contains a vertex, so the union of the "
    "sets of edges containing each vertex is the set of all edges.  Compare "
    "~ incsetpr .",
    hyps=[("v", f"|- V = {VG}"), ("e", "|- E = ( Edg ` G )")],
    dvlines=["$d e v E $.  $d e v G $.  $d e v V $."],
    concl=f"|- ( G e. USGraph -> U_ v e. V {INC} = E )",
    steps=[
        ("i", "iunrab", "", f"|- U_ v e. V {INC} = {RAB}"),
        ("s1", "simpl", "", f"|- ( {C} -> G e. USGraph )"),
        ("ui", "usgruhgr", "", "|- ( G e. USGraph -> G e. UHGraph )"),
        ("s2", "syl", "s1 ui"),
        ("s3", "simpr", "", f"|- ( {C} -> e e. E )"),
        ("s4", "eleqtrdi", "s3 e"),
        ("ni", "uhgredgn0", "", "|- ( ( G e. UHGraph /\\ e e. ( Edg ` G ) ) "
         f"-> e e. ( ~P {VG} \\ {{ (/) }} ) )"),
        ("s5", "syl2anc", "s2 s4 ni"),
        ("di", "eldifsn", "", f"|- ( e e. ( ~P {VG} \\ {{ (/) }} ) <-> "
         f"( e e. ~P {VG} /\\ e =/= (/) ) )"),
        ("s6", "sylib", "s5 di"),
        ("s7", "simpld", "s6"),
        ("pi", "elpwi", "", f"|- ( e e. ~P {VG} -> e C_ {VG} )"),
        ("s8", "syl", "s7 pi"),
        ("s9", "sseqtrrdi", "s8 v"),
        ("s10", "simprd", "s6"),
        ("ri", "ssn0rex", "", f"|- ( ( e C_ V /\\ e =/= (/) ) -> {EX} )"),
        ("s11", "syl2anc", "s9 s10 ri"),
        ("r", "ralrimiva", "s11"),
        ("rb", "rabid2", "", f"|- ( E = {RAB} <-> A. e e. E {EX} )"),
        ("q1", "sylibr", "r rb"),
        ("q2", "eqcomd", "q1"),
        ("qed", "eqtrid", "i q2"),
    ],
)

ALL = [usgriunincset]
