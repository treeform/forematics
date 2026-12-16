"""After building, run python3 tests/test_verifier.py."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


PROJECT = Path(__file__).resolve().parents[1]
BINARY = os.environ.get("FOREMATICS_BINARY", str(PROJECT / "forematics"))
AXIOMS = "$c tag a b $.\na0 $a tag a $.\nb0 $a tag b $.\n"


class VerifierTest(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory(dir=PROJECT)
        self.addCleanup(temp.cleanup)
        self.database = Path(temp.name, "test.mm")

    def verify(self, database):
        self.database.write_bytes(database.encode("utf-8"))
        return subprocess.run(
            [BINARY, self.database], capture_output=True, text=True, timeout=10
        )

    def accepts(self, database):
        run = self.verify(database)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def rejects(self, database):
        run = self.verify(database)
        diagnostics = run.stdout + run.stderr
        self.assertGreater(run.returncode, 0, diagnostics)
        self.assertNotRegex(diagnostics, "Defect|Traceback|SIGSEGV")
        return diagnostics

    def test_index_boundaries(self):
        # T and UA address the last one-letter entry and first two-letter entry.
        declarations = "".join(f"ax{i} $a tag s{i} $.\n" for i in range(1, 22))
        symbols = " ".join(f"s{i}" for i in range(1, 22))
        labels = " ".join(f"ax{i}" for i in range(1, 22))
        self.accepts(
            f"$c tag {symbols} $.\n" + declarations
            + f"twenty $p tag s20 $= ( {labels} ) T $.\n"
            + f"next $p tag s21 $= ( {labels} ) U A $.\n"
        )

    def test_malformed_compressed_steps(self):
        # The long, unfinished number has no instruction to execute. Its
        # accumulation must fail cleanly even with compiler checks disabled.
        diagnostics = self.rejects(AXIOMS + "t $p tag a $= ( a0 ) " + "U" * 128 + " $.")
        self.assertRegex(diagnostics.lower(), "too large|overflow")
        for steps in ("U", "UZ", "Z", "B", "A!"):
            with self.subTest(steps=steps):
                self.rejects(AXIOMS + f"t $p tag a $= ( a0 ) {steps} $.")

    def test_empty_label_table(self):
        self.rejects(AXIOMS + "t $p tag a $= ( ) A $.")
        self.accepts(AXIOMS + "${ h $e tag a $. t $p tag a $= ( ) A $. $}")

    def test_all_compressed_label_entries_are_checked(self):
        scoped = AXIOMS + "${ h $e tag a $. $} "
        for label in ("missing", "h", "t"):
            with self.subTest(label=label):
                self.rejects(scoped + f"t $p tag a $= ( a0 {label} ) A $.")

    def test_variable_free_essential_hypotheses(self):
        rules = AXIOMS + "${ h $e tag a $. keep $a tag a $. $}\n"
        for good, bad in (("a0 keep", "b0 keep"),
                          ("( a0 keep ) AB", "( b0 keep ) AB")):
            with self.subTest(good=good):
                self.accepts(rules + f"t $p tag a $= {good} $.")
                self.rejects(rules + f"t $p tag a $= {bad} $.")

    def test_required_floating_hypothesis(self):
        prefix = "$c term $. $v x $. "
        self.accepts(prefix + "hx $f term x $. ax $a term x $.")
        for body in ("ax $a term x $.", "h $e term x $.",
                     "${ hx $f term x $. $} ax $a term x $."):
            with self.subTest(body=body):
                self.rejects(prefix + body)

    def test_interleaved_hypotheses_keep_declaration_order(self):
        self.accepts("""\
$c t proof k $. $v x y $. hx $f t x $.
term $a t k $. premise $a proof k $.
${ h $e proof k $. hy $f t y $. rule $a t x y $. $}
copy $p t k k $= term premise term rule $.
""")

    def test_declaration_scopes(self):
        prefix = "$c a b $. ${ $v x $. first $f a x $. $} "
        self.accepts(prefix + "${ $v x $. second $f a x $. $}")
        for suffix in ("$c x $.", "x $a a $.", "$v x $. $d x x $.",
                       "${ $c c $. $}", "$v x $. second $f b x $.",
                       "$v x $. ${ $v x $. $}", "first $a a $."):
            with self.subTest(suffix=suffix):
                self.rejects(prefix + suffix)

    def test_disjoint_variables(self):
        rules = """\
$c term pair $. $v x y $. hx $f term x $. hy $f term y $.
${ $d x y $. make $a term pair x y $. $}
"""
        theorem = "t $p term pair y x $= hy hx make $."
        self.accepts(rules + "$d x y $. " + theorem)
        self.rejects(rules + theorem)

    def test_missing_delimiters_and_dangling_label(self):
        for suffix in ("t $p tag a $.", "t $p tag a $= a0", "${ abandoned $}",
                       "$( unfinished", "$( first $( nested $)"):
            with self.subTest(suffix=suffix):
                self.rejects(AXIOMS + suffix)

    def test_nul_is_an_input_error_even_in_a_comment(self):
        self.accepts(AXIOMS + "$( comment $) t $p tag a $= a0 $.")
        for suffix in ("$( com\0ment $)", "\0"):
            with self.subTest(suffix=suffix):
                self.rejects(AXIOMS + suffix)


if __name__ == "__main__":
    unittest.main()
