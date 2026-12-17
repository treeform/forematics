"""Check Forematics' bundled edition, independently of generic verifier tests."""
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from with_extensions import assemble

BINARY = os.environ.get("FOREMATICS_BINARY", str(ROOT / "forematics"))
LOGIC = {"ax-mp", "ax-gen"} | {f"ax-{i}" for i in range(1, 14)}
ZFC = {"ax-ext", "ax-rep", "ax-pow", "ax-un", "ax-reg", "ax-inf", "ax-ac"}
PROOF = re.compile(r"(?<!\S)(\S+)\s+\$p\s+[^$]*\$=([^$]*)\$\.")


def active(name):
    data = (ROOT / "mm" / name).read_text(encoding="utf-8")
    return re.sub(r"\$\(.*?\$\)", " ", data, flags=re.S)


def assumptions(text):
    # set.mm marks definitions with df- and uses separate syntax typecodes.
    return {name for name in re.findall(r"(?<!\S)(\S+)\s+\$a\s+\|-\s", text)
            if not name.startswith("df-")}


class FoundationsTest(unittest.TestCase):
    def test_core(self):
        core = active("set.mm")
        self.assertSetEqual(assumptions(core), LOGIC | ZFC)
        self.assertFalse("$[" in core, "The default edition must be self-contained")
        for proof in PROOF.finditer(core):
            self.assertNotIn("?", proof[2], proof[1])

    def test_drafts_are_inactive(self):
        self.assertFalse(active("unfinished.mm").strip())

    def test_groth_closure(self):
        extension = active("groth.mm")
        self.assertSetEqual(assumptions(extension), {"ax-groth"})
        dependent = {"ax-groth"}
        for label, proof in PROOF.findall(extension):
            # A compressed proof lists its references before the closing parenthesis.
            self.assertFalse(dependent.isdisjoint(proof.partition(")")[0].split()), label)
            dependent.add(label)
        self.assertIn("gruex", dependent)
        self.assertIn("rr-grothshort", dependent)

    def test_independent_extensions(self):
        with TemporaryDirectory(dir=ROOT) as tmp:
            target = Path(tmp) / "edition.mm"
            for name in ("groth", "extra"):
                with self.subTest(name=name):
                    target.write_bytes(assemble([name]))
                    subprocess.run([BINARY, target], stdout=subprocess.DEVNULL, check=True)


if __name__ == "__main__":
    unittest.main()
