"""Check Forematics' bundled edition, independently of generic verifier tests."""
from pathlib import Path
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
LOGIC = {"ax-mp", "ax-gen"} | {f"ax-{i}" for i in range(1, 14)}
ZFC = {"ax-ext", "ax-rep", "ax-pow", "ax-un", "ax-reg", "ax-inf", "ax-ac"}
HILBERT = {"ax-hilspace", "ax-hilprod"}
PROVABILITY = {"ax-prv1", "ax-prv2", "ax-prv3"}
GOLDBACH = {"ax-hgt749", "ax-ros335", "ax-ros336", "ax-bgbltosilva", "ax-hgprmladder"}
ADDITIONAL = {"ax-groth", "ax-exfinfld"} | HILBERT | PROVABILITY | GOLDBACH
PROOF = re.compile(r"(?<!\S)(\S+)\s+\$p\s+[^$]*\$=([^$]*)\$\.")


def active(name):
    data = (ROOT / "mm" / name).read_text(encoding="utf-8")
    return re.sub(r"\$\(.*?\$\)", " ", data, flags=re.S)


def assumptions(text):
    # set.mm marks definitions with df- and uses separate syntax typecodes.
    return {name for name in re.findall(r"(?<!\S)(\S+)\s+\$a\s+\|-\s", text)
            if not name.startswith("df-")}


class FoundationsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.database = active("set.mm")
        cls.dependencies = {}
        # Proof references point backward. For compressed proofs the labels
        # precede the closing parenthesis, followed by encoded proof steps.
        for match in PROOF.finditer(cls.database):
            label, proof = match.groups()
            if "?" in proof:
                raise AssertionError(f"Incomplete proof of {label}")
            refs = proof.partition(")")[0].split()
            used = ADDITIONAL.intersection(refs)
            for ref in refs:
                if ref in cls.dependencies:
                    used.update(cls.dependencies[ref])
            cls.dependencies[label] = used

    def test_foundations(self):
        self.assertSetEqual(assumptions(self.database), LOGIC | ZFC | ADDITIONAL)
        self.assertFalse("$[" in self.database, "The database must be self-contained")
        self.assertFalse("df-gmdl " in self.database)

    def test_drafts_are_inactive(self):
        self.assertFalse(active("unfinished.mm").strip())

    def test_groth_closure(self):
        original = set("""
            axgroth5 axgroth2 grothpw grothpwex axgroth6 grothomex grothac
            axgroth3 axgroth4 grothprim grothtsk inaprc tskmval tskmid tskmcl
            sstskm eltskm inaex gruex rr-groth rr-grothprim rr-grothshort
        """.split())
        for label in original:
            self.assertEqual(self.dependencies[label], {"ax-groth"}, label)

    def test_derived_statements(self):
        for label in ("ax-sep", "ax-hilex", "ax-xrssca", "ax-xrsvsca",
                      "xrge0slmod", "sitmcl", "sitmf", "nrt2irr"):
            self.assertEqual(self.dependencies[label], set(), label)
        self.assertIn("nrt2irrALT", self.dependencies)
        self.assertIsNotNone(re.search(r"\bax-flt\s+\$e\s", self.database))
        postulates = """
            ax-hfvadd ax-hvcom ax-hvass ax-hv0cl ax-hvaddid ax-hfvmul
            ax-hvmulid ax-hvmulass ax-hvdistr1 ax-hvdistr2 ax-hvmul0
            ax-hfi ax-his1 ax-his2 ax-his3 ax-his4 ax-hcompl
        """
        for label in postulates.split():
            used = self.dependencies[label]
            self.assertIn("ax-hilspace", used, label)
            self.assertLessEqual(used, HILBERT, label)
        self.assertEqual(self.dependencies["ax-tgoldbachgt"], self.dependencies["tgoldbachgt"])

    def test_other_assumptions(self):
        self.assertEqual(self.dependencies["tgoldbach"], GOLDBACH)
        self.assertEqual(self.dependencies["aks5"], {"ax-exfinfld"})
        self.assertEqual(self.dependencies["bj-godellob"], PROVABILITY)


if __name__ == "__main__":
    unittest.main()
