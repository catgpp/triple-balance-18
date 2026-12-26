"""Recount every pair and triple of the example. Standard library only."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import ast
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent


def verify():
    rows = json.loads((ROOT/'witness24.json').read_text(encoding='ascii'))
    labels = '0123456789'
    assert len(rows) == 18 and all(''.join(sorted(r)) == labels for r in rows)
    paper = (ROOT/'paper.tex').read_text(encoding='utf-8')
    words = re.findall(r'(?<!\d)\d{10}(?!\d)', paper)
    assert words[::3] + words[1::3] + words[2::3] == rows
    lean = (ROOT/'TenWitness.lean').read_text(encoding='utf-8')
    w = ast.literal_eval(lean.split(':=',1)[1].split('def Rankings',1)[0].strip())
    assert [''.join(map(str,r)) for r in w] == rows
    html = (ROOT/'inspect.html').read_text(encoding='utf-8')
    match = re.search(r'<script id="data" type="application/json">(.*?)</script>', html)
    assert match and json.loads(match.group(1)) == rows
    assert all(sum(r.index(a)<r.index(b) for r in rows)==9 for a,b in combinations(labels,2))
    histogram = Counter()
    bad = {}
    for group in combinations(labels,3):
        key = ''.join(group)
        counts = [sum(r.index(a)<r.index(b)<r.index(c) for r in rows)
                  for a,b,c in permutations(group)]
        assert sum(counts)==18
        histogram.update(counts)
        if any(x!=3 for x in counts):
            bad[key] = '&'.join(map(str,counts))
            print(key, *counts, 'cost',sum((x-3)**2 for x in counts))
    printed = re.findall(r'(?m)^(\d{3}) *&(\d&\d&\d&\d&\d&\d)&4', paper)
    assert len(printed)==len(bad)==6 and dict(printed)==bad
    energy = sum((x-3)**2 * count for x,count in histogram.items())
    assert histogram == {2:12, 3:696, 4:12} and energy==24
    print('45 balanced pairs, 114 balanced triples, 6 exceptional triples.')
    print('Order counts:',dict(sorted(histogram.items())), 'E =',energy)
    print('Attainability only. For the lower bound see the manuscript and reproduction.zip.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep checks enabled.')
    verify()
    manifest = ROOT/'SHA256SUMS.txt'
    if manifest.exists():
        for line in manifest.read_text(encoding='ascii').splitlines():
            sha, name = line.split('  ',1)
            path = (ROOT/name).resolve()
            assert path.is_relative_to(ROOT) and hashlib.sha256(path.read_bytes()).hexdigest()==sha, name
        print('Release checksums verified.')

