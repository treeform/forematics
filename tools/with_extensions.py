"""Build a separate Metamath edition with explicitly chosen extra assumptions."""
import argparse
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]


def assemble(names):
    """Place proofs in their source sections to preserve mathbox attribution."""
    database = (ROOT / "mm/set.mm").read_bytes()
    for name in names:
        if name not in ("groth", "extra"):
            raise ValueError(f"Unknown extension {name}")
        source = (ROOT / f"mm/{name}.mm").read_bytes()
        parts = re.split(rb"(?m)^\$\( Section ([\w.-]+) \$\)\r?\n", source)
        if len(parts) == 1 or re.sub(rb"\$\(.*?\$\)", b"", parts[0], flags=re.S).strip():
            raise ValueError(f"Expected section markers in {name}.mm")
        for section, statements in zip(parts[1::2], parts[2::2]):
            end = b"$( End $[ " + section + b" $] $)"
            if database.count(end) != 1:
                raise ValueError(f"Expected one end marker for {section.decode()}")
            database = database.replace(end, statements + b"\n" + end)
    return database


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("extensions", nargs="+", choices=["groth", "extra"])
    names = sorted(set(parser.parse_args().extensions))
    output = ROOT / "tmp" / ("set-with-" + "-".join(names) + ".mm")
    output.parent.mkdir(exist_ok=True)
    output.write_bytes(assemble(names))
    print(output)
