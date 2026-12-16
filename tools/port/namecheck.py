"""Checks that every Mathlib name cited by worker modules is in a source dump.

Usage, from the repository root:
  python3 -I tools/port/namecheck.py all_sources.lean module1 module2 ...
"""
import sys, re, importlib
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
src = open(sys.argv[1], encoding='utf-8').read()
miss = []
for name in sys.argv[2:]:
    m = importlib.import_module(name)
    assert m.AUTHOR == 'opus'
    for t in m.ALL:
        n = t['lean']
        if not n:
            print('helper (no Mathlib claim):', t['label']); continue
        n = n.replace('__', '_').replace('<HTML>&#8320;</HTML>', '₀')
        short = n.split('.')[-1]
        pat = r"(theorem|lemma|alias)\s+(protected\s+)?(_root_\.)?(%s|%s)(\s|\(|\[|:|\{)|to_additive[^\]]*\s(%s|%s)(\s|,|\])" % (re.escape(n), re.escape(short), re.escape(n), re.escape(short))
        if not re.search(pat, src):
            miss.append((t['label'], n))
    print(name, len(m.ALL), 'theorems')
print('missing:', miss)
