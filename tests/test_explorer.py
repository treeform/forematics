"""Run after nimble build: python3 tests/test_explorer.py"""
from html.parser import HTMLParser
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import unittest
from urllib.parse import unquote, urlsplit
from xml.etree import ElementTree


PROJECT = Path(__file__).resolve().parents[1]
BINARY = PROJECT / "forematics"
DATABASE = """\
$c |- T F $.
$( An assertion with literal <sample> & a forward reference to ~ twice . $)
base $a |- T $.
other $a |- F $.
${
  left $e |- T $.
  right $e |- T $.
  join $a |- T $.
$}
$( Apply the same saved derivation to both hypotheses. $)
twice $p |- T $= ( base join ) AZCB $.
"""


class Page(HTMLParser):
    def __init__(self, path):
        super().__init__()
        self.ids = set()
        self.links = []
        self.tags = []
        self.words = []
        self.heading = None
        self.headings = {}
        self.row = None
        self.row_links = {}
        self.feed(path.read_text(encoding="utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        self.tags.append(tag)
        if tag in {"h1", "h2", "h3", "h4"}:
            self.heading = []
        if tag == "tr" and "id" in attrs:
            self.row = attrs["id"]
            self.row_links[self.row] = []
        if "id" in attrs:
            self.ids.add(attrs["id"])
        for attr in ("href", "src", "action"):
            if attr in attrs:
                self.links.append(attrs[attr])
                if self.row is not None and attr == "href":
                    self.row_links[self.row].append(attrs[attr])

    def handle_endtag(self, tag):
        if tag == "tr":
            self.row = None
        if tag in {"h1", "h2", "h3", "h4"} and self.heading is not None:
            title = " ".join(" ".join(self.heading).split())
            self.headings.setdefault(tag, []).append(title)
            self.heading = None

    def handle_data(self, data):
        self.words.append(data)
        if self.heading is not None:
            self.heading.append(data)

    @property
    def text(self):
        return " ".join(" ".join(self.words).split())


class ExplorerTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory(dir=PROJECT)
        self.addCleanup(tmp.cleanup)
        self.database = Path(tmp.name, "example.mm")
        self.site = Path(tmp.name, "html")

    def run_cli(self, *args):
        return subprocess.run(
            [BINARY, *args], cwd=PROJECT, capture_output=True, text=True, timeout=30
        )

    def test_explorer(self):
        def heading(divider, title):
            return f"$(\n{divider}\n{title}\n{divider}\n$)\n"

        # Introductory statements without a third-level heading get a page.
        # Scoped $e labels do not affect the published statement numbers.
        part, chapter, section, subheading = ("#" * 79, "#*" * 40, "=-" * 40, "-." * 40)
        database = heading(part, "Part one") + heading(chapter, "First chapter") + DATABASE
        database += "".join(f"ax{i} $a |- T $.\n" for i in range(5, 104))
        database += heading(section, "First section") + "a104 $a |- T $.\n"
        database += heading(subheading, "First case") + "a105 $a |- T $.\n"
        database += heading(section, "Next section") + "a106 $a |- T $.\n"
        database += heading(subheading, "Another case") + "a107 $a |- T $.\n"
        database += heading(chapter, "Second chapter") + "a108 $a |- T $.\n"
        database += heading(section, "New section") + "a109 $a |- T $.\n"
        database += heading(part, "Part two") + "a110 $a |- T $.\n"
        database += heading(chapter, "Last chapter") + heading(section, "Final section")
        database += "final $p |- T $= base $.\n"
        self.database.write_text(database)
        verified = self.run_cli(self.database)
        self.assertEqual(verified.returncode, 0, verified.stderr)
        self.assertEqual(verified.stdout.splitlines(), ["Verifying twice", "Verifying final"])

        generated = self.run_cli("explore", self.database, self.site)
        self.assertEqual(generated.returncode, 0, generated.stderr + generated.stdout)
        pages = {path.name: Page(path) for path in self.site.glob("*.html")}
        ranges = [(1, 103), (104, 105), (106, 107), (108, 108), (109, 109), (110, 110), (111, 111)]
        expected_sections = {f"section{first}.html" for first, _ in ranges}
        self.assertEqual({name for name in pages if name.startswith("section")}, expected_sections)
        self.assertFalse(any(name.startswith("mmtheorems") for name in pages))
        self.assertEqual(len([name for name in pages if name.startswith("th")]), 111)
        contents = pages["index.html"]
        self.assertNotIn("zfc", contents.ids)
        self.assertIn("tree.html", contents.links)
        for page in (contents, pages["tree.html"]):
            self.assertIn("tree", page.ids)
            self.assertIn("ai-only", page.ids)
            self.assertEqual(page.tags.count("canvas"), 1)
            self.assertTrue({"tree-index.js", "tree.js", "tree.css"} <= set(page.links))
        self.assertLess(contents.tags.index("canvas"), contents.tags.index("main"))
        self.assertTrue({"main", "contents", "catalogue-query"} <= contents.ids)
        self.assertTrue({"#main", "explorer.css", "search.html"} <= set(contents.links))
        self.assertIn("https://us.metamath.org/", contents.links)
        self.assertIn("https://creativecommons.org/publicdomain/zero/1.0/", contents.links)
        self.assertIn("https://github.com/treeform/forematics/blob/master/LICENSE", contents.links)
        self.assertNotIn("catalogue-query", pages["tree.html"].ids)
        for start, end in ranges:
            filename = f"section{start}.html"
            with self.subTest(section=filename):
                statements = {f"mm{i}s" for i in range(start, end + 1)}
                anchors = {key for key in pages[filename].ids if re.fullmatch(r"mm\d+s", key)}
                self.assertEqual(anchors, statements)
                self.assertIn(filename, {urlsplit(link).path for link in contents.links})
                for i in range(start, end + 1):
                    self.assertIn(f"th{i}.html", pages[filename].links)
                    self.assertIn(f"{filename}#mm{i}s", pages[f"th{i}.html"].links)

        def numbered(number, title):
            return rf"(?<![\d.]){re.escape(number)}[.\s·–—:]*{re.escape(title)}"

        numbered_sections = [
            (104, "1.1.1", "First section"), (106, "1.1.2", "Next section"),
            (109, "1.2.1", "New section"), (111, "2.1.1", "Final section"),
        ]
        for first, number, title in numbered_sections:
            pattern = numbered(number, title)
            self.assertRegex(contents.text, pattern)
            self.assertRegex(" ".join(pages[f"section{first}.html"].headings["h1"]), pattern)
            self.assertRegex(pages[f"th{first}.html"].text, pattern)
        for first, detail, number, title in [
            (104, 105, "1.1.1.1", "First case"), (106, 107, "1.1.2.1", "Another case")
        ]:
            headings = pages[f"section{first}.html"].headings
            subheads = [text for tag, texts in headings.items() if tag != "h1" for text in texts]
            self.assertRegex(" ".join(subheads), numbered(number, title))
            self.assertRegex(pages[f"th{detail}.html"].text, numbered(number, title))
        self.assertRegex(pages["th109.html"].text, numbered("1.2", "Second chapter"))
        self.assertIn("th4.html", pages["th1.html"].links)
        self.assertIn("<sample> &", pages["th1.html"].text)
        self.assertNotIn("sample", pages["th1.html"].tags)
        self.assertIn("left", pages["th3.html"].text)
        self.assertIn("right", pages["th3.html"].text)
        self.assertNotIn("left", pages["th107.html"].text)
        proof = pages["th4.html"].row_links
        self.assertEqual(set(proof), {"step-1", "step-2"})
        self.assertIn("th1.html", proof["step-1"])
        self.assertIn("th3.html", proof["step-2"])
        self.assertEqual(proof["step-2"].count("#step-1"), 2)

        for name, page in pages.items():
            self.assertNotIn("header", page.tags, name)
            self.assertNotIn("footer", page.tags, name)
            for link in page.links:
                url = urlsplit(link)
                if url.scheme or url.netloc:
                    continue
                target = unquote(url.path) or name
                self.assertTrue((self.site / target).is_file(), (name, link))
                if url.fragment and target in pages:
                    self.assertIn(unquote(url.fragment), pages[target].ids, (name, link))

        # A preview ending mid-introduction should remove the later section and detail files.
        smaller = self.run_cli("explore", self.database, self.site, "--theorems", "1")
        self.assertEqual(smaller.returncode, 0, smaller.stderr)
        self.assertEqual({p.name for p in self.site.glob("section*.html")}, {"section1.html"})
        self.assertEqual(
            {p.name for p in self.site.glob("th*.html")}, {f"th{i}.html" for i in range(1, 5)}
        )
        preview = Page(self.site / "section1.html")
        self.assertIn("mm4s", preview.ids)
        self.assertNotIn("mm5s", preview.ids)

    def test_set_mm_reading_guide(self):
        # Resolve by label and assertion kind, even if the page numbers shift.
        core = "ax-ext ax-rep ax-pow ax-un ax-reg ax-inf ax-ac".split()
        axioms = core + ["ax-sep", "ax-nul", "ax-pr"]
        proofs = ("axsep axnul axpr sqrt2irr ftc1 ftc2 broucube flt3 flt4 "
                  "prvncefirst abelruffini5 pascalbr minkowski heron heronaread "
                  "morleyConnes morleyTrig descartesg").split()
        for extra in ([], ["earlier"]):
            labels = extra + axioms + ["fta"] + proofs
            self.database.write_text(
                "$c |- T $.\n"
                + "".join(f"{label} $a |- T $.\n" for label in extra + axioms + ["fta"])
                + "".join(f"{label} $p |- T $= ax-ext $.\n" for label in proofs)
            )
            result = self.run_cli("explore", self.database, self.site)
            self.assertEqual(result.returncode, 0, result.stderr)
            html = (self.site / "index.html").read_text()
            self.assertLess(html.index('id="zfc"'), html.index('id="theorems"'))
            self.assertLess(html.index('id="theorems"'), html.index('id="contents"'))
            rows = re.findall(r'<li id="theorem-(\d+)">(.*?)</li>', html, re.S)
            self.assertEqual([int(number) for number, _ in rows], list(range(1, 101)))
            guide = html.split('id="zfc"')[1].split('id="contents"')[0]
            zfc = guide.split("</section>")[0]
            self.assertEqual(re.findall(r"<code>(.*?)</code>", zfc), core)
            self.assertEqual(re.findall(r'href="(th[0-9]+[.]html)"', zfc),
                             [f"th{labels.index(label) + 1}.html" for label in core])
            self.assertNotIn("derived-list", guide)
            for label in ["ax-sep", "ax-nul", "ax-pr", "axsep", "axnul", "axpr"]:
                filename = f"th{labels.index(label) + 1}.html"
                self.assertNotIn(f'href="{filename}"', guide)
                self.assertIn(label, Page(self.site / filename).headings["h1"])
            self.assertNotIn(f'href="th{labels.index("fta") + 1}.html"', guide)
            rows = dict(rows)
            self.assertIn("6 of 100 proved in this edition", guide)
            self.assertIn("5 partial · 89 missing", guide)
            for number, label in [(1, "sqrt2irr"), (15, "ftc1"), (15, "ftc2"),
                                  (40, "minkowski"), (57, "heron"), (57, "heronaread"),
                                  (84, "morleyConnes"), (84, "morleyTrig"), (100, "descartesg")]:
                url = f"th{labels.index(label) + 1}.html"
                self.assertIn(f'<a href="{url}"><code>{label}</code></a>', rows[str(number)])
            for number, label, scope in [
                (6, "prvncefirst", "First theorem with a derivation checker"),
                (16, "abelruffini5", "Generic monic quintic"),
                (28, "pascalbr", "Bracket identity"),
                (33, "flt3", "n = 3"), (33, "flt4", "n = 4"),
                (36, "broucube", "Unit cube version"),
            ]:
                url = f"th{labels.index(label) + 1}.html"
                self.assertIn("Partial", rows[str(number)])
                self.assertIn(f'<a href="{url}">{scope}</a>', rows[str(number)])
            self.assertIn("Not included in this edition", rows["2"])
            self.assertIn("Not yet formalized here", rows["99"])

        # A shorter edition may include just the cubic case of Fermat's theorem.
        preview = self.run_cli("explore", self.database, self.site, "--theorems", "8")
        self.assertEqual(preview.returncode, 0, preview.stderr)
        html = (self.site / "index.html").read_text()
        self.assertIn("2 of 100 proved in this edition", html)
        self.assertIn("2 partial · 96 missing", html)
        self.assertIn(">n = 3</a>", html)
        self.assertNotIn(">n = 4</a>", html)

    def test_tree_counts_direct_dependencies_once_per_proof(self):
        self.database.write_text(DATABASE + """\
$c <tag> $.
syntax $a <tag> T $.
$( AI generated: definitions are not proofs. $)
df-base $a |- T $.
$(
=-=-=-=-
More proofs
=-=-=-=-
$)
$( AI
   generated: this proof was submitted by an AI model. $)
repeat $p |- T $= twice twice join $.
$( Proof prepared with AI assistance. $)
result $p |- T $= repeat base join $.
""")

        def index():
            script = (self.site / "tree-index.js").read_text(encoding="utf-8")
            return json.loads(re.fullmatch(r"const treeData\s*=\s*(.*);\s*", script, re.S)[1])

        def section(first):
            script = (self.site / f"tree-{first}.js").read_text(encoding="utf-8")
            return json.loads(re.fullmatch(rf"treeSection\({first},\s*(.*)\);\s*", script, re.S)[1])

        generated = self.run_cli("explore", self.database, self.site)
        self.assertEqual(generated.returncode, 0, generated.stderr)
        tree = index()
        self.assertEqual(tree["labels"], [
            "base", "other", "join", "twice", "syntax", "df-base", "repeat", "result"
        ])
        self.assertEqual(tree["kinds"], "AAATSDTT")
        self.assertEqual(tree["aiProofs"], [7])
        self.assertEqual(tree["uses"], [2, 0, 3, 1, 0, 0, 1, 0])
        self.assertEqual(set(tree["axioms"]), {"1", "2", "3"})
        self.assertIn("<sample> & a forward reference to twice", tree["axioms"]["1"][1])
        self.assertIn("⇒", tree["axioms"]["3"][0])
        self.assertEqual(
            [(s["first"], s["title"], s["sources"]) for s in tree["sections"]],
            [(1, "Statements", []), (7, "More proofs", [[1, 4]])],
        )
        first = section(1)
        self.assertEqual(first[2][0], tree["axioms"]["3"][0])
        self.assertIn("&lt;tag&gt;", first[4][0])
        self.assertEqual([sorted(ids) for _, ids in first], [[], [], [], [1, 3], [], []])
        self.assertEqual([sorted(ids) for _, ids in section(7)], [[3, 4], [1, 3, 7]])

        preview = self.run_cli("explore", self.database, self.site, "--theorems", "1")
        self.assertEqual(preview.returncode, 0, preview.stderr)
        self.assertEqual(index()["uses"], [1, 0, 1, 0])
        self.assertEqual(index()["aiProofs"], [])
        self.assertEqual(len(section(1)), 4)
        self.assertFalse((self.site / "tree-7.js").exists())

    def test_adjacent_proof_diffs_preserve_expressions(self):
        # The two occurrences of "A +" bound separate edits with an unchanged
        # parenthesized island. In the middle row, v is both new and removed.
        first = "|- ( A + x y ) + ( A + z ) keep"
        middle = "|- ( A + u v ) + ( A + w ) keep"
        last = "|- ( A + u t ) + ( A + w )"
        self.database.write_text(f"""\
$c |- ( ) + A x y z u v w t keep $.
start $a {first} $.
${{ h1 $e {first} $. move $a {middle} $. $}}
${{ h2 $e {middle} $. finish $a {last} $. $}}
result $p {last} $= start move finish $.
""")
        generated = self.run_cli("explore", self.database, self.site)
        self.assertEqual(generated.returncode, 0, generated.stderr + generated.stdout)

        # This fixture's proof table uses plain math tokens and no HTML entities.
        html = (self.site / "th4.html").read_text()
        table = ElementTree.fromstring(re.search(r"<table\b.*?</table>", html, re.S)[0])
        cells = [
            td for td in table.findall("./tbody/tr/td")
            if "expression" in td.get("class", "").split()
        ]
        self.assertEqual(
            [" ".join("".join(td.itertext()).split()) for td in cells], [first, middle, last]
        )

        added, removed = "diff-added", "diff-removed"
        expected = [
            [({removed}, "x y"), ({removed}, "z")],
            [({added}, "u"), ({added, removed}, "v"), ({added}, "w"), ({removed}, "keep")],
            [({added}, "t")],
        ]
        for td, wanted in zip(cells, expected):
            marked = []
            for span in td.iter("span"):
                classes = set(span.get("class", "").split()) & {added, removed}
                if classes:
                    marked.append((classes, " ".join("".join(span.itertext()).split())))
            self.assertEqual(marked, wanted)

    def test_rejects_wrong_essential_hypothesis(self):
        self.database.write_text(DATABASE)
        valid = self.run_cli("explore", self.database, self.site)
        self.assertEqual(valid.returncode, 0, valid.stderr)
        last_good_page = (self.site / "th4.html").read_bytes()

        self.database.write_text(DATABASE.replace("( base join ) AZCB", "base other join"))
        for args in [(self.database,), ("explore", self.database, self.site)]:
            with self.subTest(args=args):
                result = self.run_cli(*args)
                self.assertNotEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertEqual((self.site / "th4.html").read_bytes(), last_good_page)


if __name__ == "__main__":
    unittest.main()
