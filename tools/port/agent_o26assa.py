"""Algebra spans with one element added, from Mathlib's subalgebra lattice."""
from agent_assa2 import hyps
AUTHOR = "opus"
LAT = "Mathlib.Algebra.Algebra.Subalgebra.Lattice"
AW = "W e. AssAlg"
SR = "( SubRing ` W )"
AS = "( A ` S )"
SX = "( S u. { X } )"
UX = f"( {AS} u. {{ X }} )"
ASX = f"( A ` {SX} )"
C1 = f"( {AW} /\\ S C_ V /\\ X e. V )"
aspunsnasp = dict(
    label="aspunsnasp", lean="Algebra.adjoin__insert__adjoin", module=LAT,
    text="Adding an element to the algebraic span of a set and taking the "
    "span again gives the span of the set with the element added.  Compare "
    "~ aspss .",
    hyps=hyps("a v l"),
    concl=f"|- ( {C1} -> ( A ` {UX} ) = {ASX} )",
    steps=[
        ("w", "simp1", "", f"|- ( {C1} -> {AW} )"),
        ("sv", "simp2", "", f"|- ( {C1} -> S C_ V )"),
        ("xv", "simp3", "", f"|- ( {C1} -> X e. V )"),
        ("xs", "snssd", "xv", f"|- ( {C1} -> {{ X }} C_ V )"),
        ("sxv", "unssd", "sv xs"),
        ("asri", "aspsubrg", "a v",
         f"|- ( ( {AW} /\\ S C_ V ) -> {AS} e. {SR} )"),
        ("asr", "syl2anc", "w sv asri"),
        ("avi", "subrgss", "v", f"|- ( {AS} e. {SR} -> {AS} C_ V )"),
        ("av", "syl", "asr avi"),
        ("uxv", "unssd", "av xs"),
        ("sai", "aspssid", "a v",
         f"|- ( ( {AW} /\\ S C_ V ) -> S C_ {AS} )"),
        ("sa", "syl2anc", "w sv sai"),
        ("sui", "unss1", "",
         f"|- ( S C_ {AS} -> {SX} C_ {UX} )"),
        ("su", "syl", "sa sui"),
        ("gei", "aspss", "a v",
         f"|- ( ( {AW} /\\ {UX} C_ V /\\ {SX} C_ {UX} ) -> "
         f"{ASX} C_ ( A ` {UX} ) )"),
        ("ge", "syl3anc", "w uxv su gei"),
        ("s1", "ssun1", "", f"|- S C_ {SX}"),
        ("s1d", "a1i", "s1", f"|- ( {C1} -> S C_ {SX} )"),
        ("a1i0", "aspss", "a v",
         f"|- ( ( {AW} /\\ {SX} C_ V /\\ S C_ {SX} ) -> {AS} C_ {ASX} )"),
        ("a1", "syl3anc", "w sxv s1d a1i0"),
        ("sxi", "aspssid", "a v",
         f"|- ( ( {AW} /\\ {SX} C_ V ) -> {SX} C_ {ASX} )"),
        ("sx", "syl2anc", "w sxv sxi"),
        ("s2", "ssun2", "", f"|- {{ X }} C_ {SX}"),
        ("x1", "sstrid", "s2 sx", f"|- ( {C1} -> {{ X }} C_ {ASX} )"),
        ("ua", "unssd", "a1 x1"),
        ("tri", "aspsubrg", "a v",
         f"|- ( ( {AW} /\\ {SX} C_ V ) -> {ASX} e. {SR} )"),
        ("tr", "syl2anc", "w sxv tri"),
        ("tli", "asplss", "a v l",
         f"|- ( ( {AW} /\\ {SX} C_ V ) -> {ASX} e. L )"),
        ("tl", "syl2anc", "w sxv tli"),
        ("t", "jca", "tr tl"),
        ("lei", "aspssp", "a v l",
         f"|- ( ( {AW} /\\ ( {ASX} e. {SR} /\\ {ASX} e. L ) /\\ "
         f"{UX} C_ {ASX} ) -> ( A ` {UX} ) C_ {ASX} )"),
        ("le", "syl3anc", "w t ua lei"),
        ("qed", "eqssd", "le ge"),
    ],
)

CR = "( C ` R )"
SC = f"( S u. {{ {CR} }} )"
ASC = f"( A ` {SC} )"
C2 = f"( {AW} /\\ S C_ V /\\ R e. K )"
aspunsnascl = dict(
    label="aspunsnascl", lean="Algebra.adjoin__insert__algebraMap",
    module=LAT,
    text="Adding a lifted scalar to a set does not change its algebraic "
    "span.  Compare ~ aspsnascl .",
    hyps=hyps("a v l c f k"),
    concl=f"|- ( {C2} -> {ASC} = {AS} )",
    steps=[
        ("w", "simp1", "", f"|- ( {C2} -> {AW} )"),
        ("sv", "simp2", "", f"|- ( {C2} -> S C_ V )"),
        ("r", "simp3", "", f"|- ( {C2} -> R e. K )"),
        ("rai", "rnasclasp", "a v l c",
         f"|- ( ( {AW} /\\ S C_ V ) -> ran C C_ {AS} )"),
        ("ra", "syl2anc", "w sv rai"),
        ("fn", "asclfn", "c f k"),
        ("cri", "fnfvelrn", "",
         f"|- ( ( C Fn K /\\ R e. K ) -> {CR} e. ran C )"),
        ("crj", "mpan", "fn cri"),
        ("cr", "syl", "r crj"),
        ("ca", "sseldd", "ra cr"),
        ("csa", "snssd", "ca", f"|- ( {C2} -> {{ {CR} }} C_ {AS} )"),
        ("sai", "aspssid", "a v",
         f"|- ( ( {AW} /\\ S C_ V ) -> S C_ {AS} )"),
        ("sa", "syl2anc", "w sv sai"),
        ("ua", "unssd", "sa csa"),
        ("tri", "aspsubrg", "a v",
         f"|- ( ( {AW} /\\ S C_ V ) -> {AS} e. {SR} )"),
        ("tr", "syl2anc", "w sv tri"),
        ("tli", "asplss", "a v l",
         f"|- ( ( {AW} /\\ S C_ V ) -> {AS} e. L )"),
        ("tl", "syl2anc", "w sv tli"),
        ("t", "jca", "tr tl"),
        ("lei", "aspssp", "a v l",
         f"|- ( ( {AW} /\\ ( {AS} e. {SR} /\\ {AS} e. L ) /\\ "
         f"{SC} C_ {AS} ) -> {ASC} C_ {AS} )"),
        ("le", "syl3anc", "w t ua lei"),
        ("avi", "subrgss", "v", f"|- ( {AS} e. {SR} -> {AS} C_ V )"),
        ("av", "syl", "tr avi"),
        ("cv", "sseldd", "av ca"),
        ("cvs", "snssd", "cv", f"|- ( {C2} -> {{ {CR} }} C_ V )"),
        ("scv", "unssd", "sv cvs"),
        ("s1", "ssun1", "", f"|- S C_ {SC}"),
        ("s1d", "a1i", "s1", f"|- ( {C2} -> S C_ {SC} )"),
        ("gei", "aspss", "a v",
         f"|- ( ( {AW} /\\ {SC} C_ V /\\ S C_ {SC} ) -> {AS} C_ {ASC} )"),
        ("ge", "syl3anc", "w scv s1d gei"),
        ("qed", "eqssd", "le ge"),
    ],
)

ALL = [aspunsnasp, aspunsnascl]
