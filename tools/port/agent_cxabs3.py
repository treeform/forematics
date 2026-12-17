"""Absolute value of a complex number bounded by the larger of the absolute
values of its real and imaginary parts, from Mathlib."""
AUTHOR = "opus"
NM = "Mathlib.Analysis.Complex.Norm"
P = "A e. CC"
RA = "( Re ` A )"
IA = "( Im ` A )"
R = f"( abs ` {RA} )"
J = f"( abs ` {IA} )"
M = f"if ( {R} <_ {J} , {J} , {R} )"
Q = "( sqrt ` 2 )"
NA = "( abs ` A )"
QM = f"( {Q} x. {M} )"
R2 = f"( {R} ^ 2 )"
J2 = f"( {J} ^ 2 )"
M2 = f"( {M} ^ 2 )"


def d(s):
    """Prefixes a statement with the antecedent ` A e. CC `."""
    return f"|- ( {P} -> {s} )"


absmaxreim = dict(
    label="absmaxreim", lean="Complex.norm__le__sqrt__two__mul__max",
    module=NM,
    text="The absolute value of a complex number is at most ` sqrt 2 ` "
    "times the larger of the absolute values of its real and imaginary "
    "parts.  Compare ~ absrele and ~ absimle .",
    hyps=[],
    concl=d(f"{NA} <_ {QM}"),
    steps=[
        ("a", "id", "", d(P)),
        ("re", "recld", "a"),
        ("im", "imcld", "a"),
        ("rec", "recnd", "re"),
        ("imc", "recnd", "im"),
        ("r", "abscld", "rec"),
        ("j", "abscld", "imc"),
        ("r0", "absge0d", "rec"),
        ("j0", "absge0d", "imc"),
        ("m", "ifcld", "j r", d(f"{M} e. RR")),
        ("rm0", "max1", "",
         f"|- ( ( {R} e. RR /\\ {J} e. RR ) -> {R} <_ {M} )"),
        ("rm", "syl2anc", "r j rm0"),
        ("jm0", "max2", "",
         f"|- ( ( {R} e. RR /\\ {J} e. RR ) -> {J} <_ {M} )"),
        ("jm", "syl2anc", "r j jm0"),
        ("zr", "0red", "", d("0 e. RR")),
        ("m0", "letrd", "zr r m r0 rm"),
        ("rs0", "le2sqd", "r m r0 m0"),
        ("rs", "mpbid", "rm rs0"),
        ("js0", "le2sqd", "j m j0 m0"),
        ("js", "mpbid", "jm js0"),
        ("rsq", "resqcld", "r"),
        ("jsq", "resqcld", "j"),
        ("msq", "resqcld", "m"),
        ("ss", "le2addd", "rsq jsq msq msq rs js"),
        ("e1", "absvalsq2", "",
         d(f"( {NA} ^ 2 ) = ( ( {RA} ^ 2 ) + ( {IA} ^ 2 ) )")),
        ("e2", "absresq", "",
         f"|- ( {RA} e. RR -> {R2} = ( {RA} ^ 2 ) )"),
        ("e3", "syl", "re e2"),
        ("e4", "absresq", "",
         f"|- ( {IA} e. RR -> {J2} = ( {IA} ^ 2 ) )"),
        ("e5", "syl", "im e4"),
        ("e6", "oveq12d", "e3 e5",
         d(f"( {R2} + {J2} ) = ( ( {RA} ^ 2 ) + ( {IA} ^ 2 ) )")),
        ("e7", "eqtr4d", "e1 e6", d(f"( {NA} ^ 2 ) = ( {R2} + {J2} )")),
        ("mc", "recnd", "msq"),
        ("e8", "2timesd", "mc"),
        ("t2", "2re", ""),
        ("t2d", "a1i", "t2", d("2 e. RR")),
        ("z2", "0le2", ""),
        ("z2d", "a1i", "z2", d("0 <_ 2")),
        ("qr", "resqrtcld", "t2d z2d"),
        ("qc", "recnd", "qr"),
        ("mcc", "recnd", "m"),
        ("q1", "sqmuld", "qc mcc"),
        ("c2", "2cnd", "", d("2 e. CC")),
        ("q2", "sqsqrtd", "c2"),
        ("q3", "oveq1d", "q2",
         d(f"( ( {Q} ^ 2 ) x. {M2} ) = ( 2 x. {M2} )")),
        ("q4", "3eqtrd", "q1 q3 e8",
         d(f"( {QM} ^ 2 ) = ( {M2} + {M2} )")),
        ("l1", "3brtr4d", "ss e7 q4"),
        ("na", "abscld", "a"),
        ("na0", "absge0d", "a"),
        ("qm", "remulcld", "qr m"),
        ("q0g", "sqrtge0d", "t2d z2d"),
        ("qm0", "mulge0d", "qr m q0g m0"),
        ("fin", "le2sqd", "na qm na0 qm0"),
        ("qed", "mpbird", "l1 fin"),
    ],
)

ALL = [absmaxreim]
