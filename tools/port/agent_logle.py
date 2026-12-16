"""The real logarithm compared with 0, with the exponential and with
` ( A - 1 ) ` .  Uses ~ efge1p from agent_efle.py, which must be merged
first."""
AUTHOR = "opus"
MLOG = "Mathlib.Analysis.SpecialFunctions.Log.Basic"


def thm(label, lean, text, hyps, concl, steps):
    """Packs one theorem."""
    return dict(
        label=label, lean=lean, module=MLOG, text=text, hyps=hyps,
        concl=concl, steps=steps,
    )


def cmp0(label, lean, text, ref, rel):
    """Compares ` ( log ` A ) ` with 0 through ` A ` and 1, from ` ref ` ."""
    return thm(
        label, lean, text, [],
        f"|- ( A e. RR+ -> ( ( log ` A ) {rel} 0 <-> A {rel} 1 ) )",
        [
            ("a", ref, "", f"|- ( ( A e. RR+ /\\ 1 e. RR+ ) -> ( A {rel} 1 "
             f"<-> ( log ` A ) {rel} ( log ` 1 ) ) )"),
            ("o", "1rp", ""),
            ("b", "mpan2", "o a"),
            ("e", "log1", ""),
            ("c", "breq2i", "e", f"|- ( ( log ` A ) {rel} ( log ` 1 ) <-> "
             f"( log ` A ) {rel} 0 )"),
            ("d", "bitrdi", "b c"),
            ("r", "bicomd", "d"),
        ],
    )


loglt0b = cmp0(
    "loglt0b", "Real.log__neg__iff",
    "The logarithm of a positive real is negative iff the real is less than "
    "1.  Compare ~ loggt0b .",
    "logltb", "<",
)

logle0b = cmp0(
    "logle0b", "Real.log__nonpos__iff",
    "The logarithm of a positive real is at most 0 iff the real is at most "
    "1.  Mathlib also allows 0, whose logarithm is 0 there.  Compare "
    "~ logge0b .",
    "logleb", "<_",
)


def logef(label, lean, text, ref, rel):
    """Compares ` ( log ` A ) ` with ` B ` through ` ( exp ` B ) ` ."""
    ctx = "( A e. RR+ /\\ B e. RR )"
    return thm(
        label, lean, text, [],
        f"|- ( {ctx} -> ( ( log ` A ) {rel} B <-> A {rel} ( exp ` B ) ) )",
        [
            ("s1", "simpl", "", f"|- ( {ctx} -> A e. RR+ )"),
            ("s2", "simpr", "", f"|- ( {ctx} -> B e. RR )"),
            ("s3", "relogcld", "s1"),
            ("s4", ref, "", f"|- ( ( ( log ` A ) e. RR /\\ B e. RR ) -> "
             f"( ( log ` A ) {rel} B <-> ( exp ` ( log ` A ) ) {rel} "
             "( exp ` B ) ) )"),
            ("s5", "syl2anc", "s3 s2 s4"),
            ("s6", "reeflogd", "s1"),
            ("s7", "breq1d", "s6", f"|- ( {ctx} -> ( ( exp ` ( log ` A ) ) "
             f"{rel} ( exp ` B ) <-> A {rel} ( exp ` B ) ) )"),
            ("r", "bitrd", "s5 s7"),
        ],
    )


def eflog(label, lean, text, ref, rel):
    """Compares ` A ` with ` ( log ` B ) ` through ` ( exp ` A ) ` ."""
    ctx = "( A e. RR /\\ B e. RR+ )"
    return thm(
        label, lean, text, [],
        f"|- ( {ctx} -> ( A {rel} ( log ` B ) <-> ( exp ` A ) {rel} B ) )",
        [
            ("s1", "simpl", "", f"|- ( {ctx} -> A e. RR )"),
            ("s2", "simpr", "", f"|- ( {ctx} -> B e. RR+ )"),
            ("s3", "relogcld", "s2"),
            ("s4", ref, "", f"|- ( ( A e. RR /\\ ( log ` B ) e. RR ) -> "
             f"( A {rel} ( log ` B ) <-> ( exp ` A ) {rel} "
             "( exp ` ( log ` B ) ) ) )"),
            ("s5", "syl2anc", "s1 s3 s4"),
            ("s6", "reeflogd", "s2"),
            ("s7", "breq2d", "s6", f"|- ( {ctx} -> ( ( exp ` A ) {rel} "
             f"( exp ` ( log ` B ) ) <-> ( exp ` A ) {rel} B ) )"),
            ("r", "bitrd", "s5 s7"),
        ],
    )


logleefb = logef(
    "logleefb", "Real.log__le__iff__le__exp",
    "The logarithm of a positive real is at most a real iff the first real "
    "is at most the exponential of the second.  Compare ~ relogeftb .",
    "efle", "<_",
)

logltefb = logef(
    "logltefb", "Real.log__lt__iff__lt__exp",
    "The logarithm of a positive real is less than a real iff the first "
    "real is less than the exponential of the second.  Compare "
    "~ relogeftb .",
    "eflt", "<",
)

lelogefb = eflog(
    "lelogefb", "Real.le__log__iff__exp__le",
    "A real is at most the logarithm of a positive real iff its exponential "
    "is at most that real.  Compare ~ relogeftb .",
    "efle", "<_",
)

ltlogefb = eflog(
    "ltlogefb", "Real.lt__log__iff__exp__lt",
    "A real is less than the logarithm of a positive real iff its "
    "exponential is less than that real.  Compare ~ relogeftb .",
    "eflt", "<",
)

relogrec = thm(
    "relogrec", "Real.log__inv",
    "The logarithm of the reciprocal of a positive real is the negative of "
    "its logarithm.  Mathlib states it for every real.  Compare ~ logrec "
    "for complex arguments.",
    [],
    "|- ( A e. RR+ -> ( log ` ( 1 / A ) ) = -u ( log ` A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("o", "1rp", ""),
        ("o2", "a1i", "o", "|- ( A e. RR+ -> 1 e. RR+ )"),
        ("s2", "relogdivd", "o2 s1"),
        ("s3", "log1", ""),
        ("s4", "oveq1i", "s3", "|- ( ( log ` 1 ) - ( log ` A ) ) = "
         "( 0 - ( log ` A ) )"),
        ("s5", "df-neg", "", "|- -u ( log ` A ) = ( 0 - ( log ` A ) )"),
        ("s6", "eqtr4i", "s4 s5"),
        ("r", "eqtrdi", "s2 s6"),
    ],
)

loglesub1 = thm(
    "loglesub1", "Real.log__le__sub__one__of__pos",
    "The logarithm of a positive real is at most the real minus 1.  This is "
    "~ efge1p at the logarithm.",
    [],
    "|- ( A e. RR+ -> ( log ` A ) <_ ( A - 1 ) )",
    [
        ("s1", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("s2", "relogcld", "s1"),
        ("e", "efge1p", "", "|- ( ( log ` A ) e. RR -> "
         "( 1 + ( log ` A ) ) <_ ( exp ` ( log ` A ) ) )"),
        ("s3", "syl", "s2 e"),
        ("s4", "reeflogd", "s1"),
        ("s5", "breqtrd", "s3 s4"),
        ("o", "1red", "", "|- ( A e. RR+ -> 1 e. RR )"),
        ("a", "rpred", "s1"),
        ("s6", "leaddsub2d", "o s2 a"),
        ("r", "mpbid", "s5 s6"),
    ],
)

logge1mrec = thm(
    "logge1mrec", "Real.one__sub__inv__le__log__of__pos",
    "The logarithm of a positive real is at least 1 minus the reciprocal of "
    "the real.  This is ~ loglesub1 at the reciprocal.",
    [],
    "|- ( A e. RR+ -> ( 1 - ( 1 / A ) ) <_ ( log ` A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("s2", "rpreccld", "s1"),
        ("e", "loglesub1", "", "|- ( ( 1 / A ) e. RR+ -> "
         "( log ` ( 1 / A ) ) <_ ( ( 1 / A ) - 1 ) )"),
        ("s3", "syl", "s2 e"),
        ("g", "relogrec", "",
         "|- ( A e. RR+ -> ( log ` ( 1 / A ) ) = -u ( log ` A ) )"),
        ("s4", "eqbrtrrd", "g s3"),
        ("s5", "relogcld", "s1"),
        ("s6", "rpred", "s2"),
        ("o", "1red", "", "|- ( A e. RR+ -> 1 e. RR )"),
        ("s7", "resubcld", "s6 o"),
        ("s8", "lenegcon1d", "s5 s7 s4"),
        ("c1", "recnd", "s6"),
        ("c2", "1cnd", "", "|- ( A e. RR+ -> 1 e. CC )"),
        ("s9", "negsubdi2d", "c1 c2"),
        ("r", "eqbrtrrd", "s9 s8"),
    ],
)

log1ple = thm(
    "log1ple", "Real.log__one__add__le__self",
    "The logarithm of 1 plus a real greater than -1 is at most the real.  "
    "This is ~ loglesub1 at ` ( 1 + A ) ` .",
    [],
    "|- ( ( A e. RR /\\ -u 1 < A ) -> ( log ` ( 1 + A ) ) <_ A )",
    [
        ("s1", "simpl", "", "|- ( ( A e. RR /\\ -u 1 < A ) -> A e. RR )"),
        ("s2", "simpr", "", "|- ( ( A e. RR /\\ -u 1 < A ) -> -u 1 < A )"),
        ("o", "1red", "", "|- ( ( A e. RR /\\ -u 1 < A ) -> 1 e. RR )"),
        ("n", "renegcld", "o"),
        ("s3", "posdifd", "n s1"),
        ("c1", "1cnd", "", "|- ( ( A e. RR /\\ -u 1 < A ) -> 1 e. CC )"),
        ("ca", "recnd", "s1"),
        ("s4", "subnegd", "ca c1"),
        ("s5", "addcomd", "ca c1"),
        ("s6", "eqtrd", "s4 s5"),
        ("s7", "breq2d", "s6", "|- ( ( A e. RR /\\ -u 1 < A ) -> "
         "( 0 < ( A - -u 1 ) <-> 0 < ( 1 + A ) ) )"),
        ("s8", "bitrd", "s3 s7"),
        ("s9", "mpbid", "s2 s8"),
        ("s10", "readdcld", "o s1"),
        ("s11", "elrpd", "s10 s9"),
        ("e", "loglesub1", "", "|- ( ( 1 + A ) e. RR+ -> "
         "( log ` ( 1 + A ) ) <_ ( ( 1 + A ) - 1 ) )"),
        ("s12", "syl", "s11 e"),
        ("s13", "pncan2d", "c1 ca"),
        ("r", "breqtrd", "s12 s13"),
    ],
)

logleid = thm(
    "logleid", "Real.log__le__self",
    "The logarithm of a positive real is at most the real.  Mathlib also "
    "allows 0, whose logarithm is 0 there.",
    [],
    "|- ( A e. RR+ -> ( log ` A ) <_ A )",
    [
        ("s1", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("e", "loglesub1", "",
         "|- ( A e. RR+ -> ( log ` A ) <_ ( A - 1 ) )"),
        ("a", "rpred", "s1"),
        ("o", "1rp", ""),
        ("o2", "a1i", "o", "|- ( A e. RR+ -> 1 e. RR+ )"),
        ("s2", "ltsubrpd", "a o2"),
        ("s3", "relogcld", "s1"),
        ("o3", "1red", "", "|- ( A e. RR+ -> 1 e. RR )"),
        ("s4", "resubcld", "a o3"),
        ("s5", "ltled", "s4 a s2"),
        ("r", "letrd", "s3 s4 a e s5"),
    ],
)

loggenegrec = thm(
    "loggenegrec", "Real.neg__inv__le__log",
    "The logarithm of a positive real is at least the negative of the "
    "reciprocal of the real.  Mathlib also allows 0.  Compare "
    "~ logge1mrec .",
    [],
    "|- ( A e. RR+ -> -u ( 1 / A ) <_ ( log ` A ) )",
    [
        ("s1", "id", "", "|- ( A e. RR+ -> A e. RR+ )"),
        ("s2", "rpreccld", "s1"),
        ("s3", "rpred", "s2"),
        ("z", "0red", "", "|- ( A e. RR+ -> 0 e. RR )"),
        ("o", "1red", "", "|- ( A e. RR+ -> 1 e. RR )"),
        ("p", "0le1", ""),
        ("p2", "a1i", "p", "|- ( A e. RR+ -> 0 <_ 1 )"),
        ("s4", "lesub1d", "z o s3"),
        ("s5", "mpbid", "p2 s4"),
        ("d", "df-neg", "", "|- -u ( 1 / A ) = ( 0 - ( 1 / A ) )"),
        ("s6", "a1i", "d",
         "|- ( A e. RR+ -> -u ( 1 / A ) = ( 0 - ( 1 / A ) ) )"),
        ("s7", "eqbrtrd", "s6 s5"),
        ("g", "logge1mrec", "",
         "|- ( A e. RR+ -> ( 1 - ( 1 / A ) ) <_ ( log ` A ) )"),
        ("s8", "renegcld", "s3"),
        ("s9", "resubcld", "o s3"),
        ("s10", "relogcld", "s1"),
        ("r", "letrd", "s8 s9 s10 s7 g"),
    ],
)

ALL = [loglt0b, logle0b, logleefb, logltefb, lelogefb, ltlogefb, relogrec,
       loglesub1, logge1mrec, log1ple, logleid, loggenegrec]
