"""Replay a six-person example and check the companion references. Python 3.9+."""
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def references(catalog):
    # Check text locations only. tools/verify.py checks the release bytes.
    for section in catalog["sections"]:
        for ref in section["declarations"]:
            path = ROOT / catalog["sourceRoot"] / ref["file"]
            line = path.read_text(encoding="utf-8").splitlines()[ref["line"] - 1]
            kind, name, *_ = line.split()
            check(kind == "theorem" and ref["theorem"].endswith("." + name), ref)
    for item in catalog["comparisons"]:
        check((ROOT / item["package"]).is_file(), item["package"] + " unavailable")
    baseline = json.loads((ROOT / "benchmarks/k46/baseline.json").read_text())
    counts = {k: v["signatures"] for k, v in baseline.items() if isinstance(v, dict)}
    check(counts == catalog["comparisons"][0]["signatures"], "Signature totals changed")


def edge_cells(table):
    # Encode ABCD as ABC | ABD, then count 00, 01, 10 and 11 on nine edges.
    rows = [word[:3] + word[:2] + word[3] for word in table]
    return tuple(sum(row[i] + row[j] == cell for row in rows)
                 for i in range(3) for j in range(3, 6)
                 for cell in ("00", "01", "10", "11"))


def replay(example):
    target = tuple(example["report"])
    expected = {tuple(sorted(table)) for table in example["tables"]}
    check(target[0] == 6 and len(expected) == 2, "Expected two six-row tables")
    cells = edge_cells(example["tables"][0])
    # The two diagonal copy edges forbid mismatches. Every compatible six-bit
    # word is therefore uniquely ABC | ABD for some four-bit word ABCD.
    check(cells[1:3] == cells[17:19] == (0, 0), "Copy edges allow mismatches")

    words = [format(i, "04b") for i in range(16)]
    contributions = {}
    for word in words:
        bits = tuple(map(int, word))
        contributions[word] = (1,) + bits + tuple(a*b for a, b in combinations(bits, 2))

    encoded = {word: edge_cells([word]) for word in words}
    unions = defaultdict(set)
    matches = set()
    for table in combinations_with_replacement(words, 6):
        report = tuple(map(sum, zip(*(contributions[word] for word in table))))
        unions[report].add(6 - table.count("0000"))
        edges = tuple(map(sum, zip(*(encoded[word] for word in table))))
        check((report == target) == (edges == cells), "Disagreement in K(3,3) cells")
        if edges == cells:
            matches.add(table)

    check(matches == expected, "Unexpected set of compatible tables")
    first, second = matches
    check(set(first).isdisjoint(second), "Tables share a row")
    check(sorted(unions[target]) == example["unionSizes"] == [4, 6], "Unexpected union")
    gaps = Counter()
    for report, feasible in unions.items():
        missing = set(range(min(feasible), max(feasible) + 1)) - feasible
        n, a, b, c, d, t, *other = report
        total = a + b + c + d - 3*t
        criterion = (1 <= t < min(a, b, c, d) and other == [t]*5 and 6 <= total <= n)
        check(missing == ({total - 1} if criterion else set()), report)
        gaps.update(missing)

    check(gaps == {5: comb(5, 4)} and sum(gaps.values()) == comb(6, 5) - 1, gaps)
    print("Four sets on six people · 5 distinct reports with a gap, each missing 5")
    print("Selected report and K(3,3) encoding · 2 disjoint tables, union sizes 4 and 6")


if __name__ == "__main__":
    data = json.loads((HERE / "catalog.json").read_text(encoding="utf-8"))
    references(data)
    replay(data["finiteCheck"])
