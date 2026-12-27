"""Offline cross-check of the 27 December 2026 paper records and finite supplement."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CREDIT = ROOT / "citations/2026-12-27"
CERTS = ROOT / "supplements/2026-12-27"
PAPERS = {"k3q", "width", "annulus", "surface", "entropy", "t26",
          "gowers-cutoff", "m031-032", "m033"}


def require(ok, item):
    if not ok:
        raise ValueError(f"Verification failed for {item}")


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def verify(history, replay):
    data = json.loads((CREDIT / "papers.json").read_bytes())
    log = json.loads((CREDIT / "events.json").read_bytes())
    require(log["repository"] == data["repository"] == "hopperlabs-ai/hopper-math-open-source",
            "repository")
    events = {e["id"]: e for e in log["events"] if e["type"] == "PushEvent"}
    require(set(events) == {"30969510308", "31006894496"}, "push records")
    require({p["id"] for p in data["papers"]} == PAPERS and
            len(data["papers"]) == len(PAPERS), "paper list")
    cff = (ROOT / "CITATION.cff").read_text(encoding="utf-8")
    bib = (CREDIT / "papers.bib").read_text(encoding="utf-8")
    guide = (CREDIT / "README.md").read_text(encoding="utf-8")
    files = 0
    for p in data["papers"]:
        name = p["id"]
        event = events[p["push_event"]]
        first, head = p["first_pdf_commit"], p["push_head"]
        require(event["public"] is True and event["ref"] == "refs/heads/main"
                and head == event["head"] and p["public_by_utc"] == event["created_at"], name)
        require(all(re.fullmatch("[0-9a-f]{40}", x) for x in (first, head)), name)
        folder = f"releases/{p['edition_date']}/{p['collection_version']}/{name}"
        require(folder == p["folder"] and re.fullmatch(r"releases/2026-12-\d\d/v[12]/[\w-]+", folder),
                folder)
        url = f"https://github.com/{data['repository']}/blob/{first}/{folder}/paper.pdf"
        require(all(url in s and p["title"] in s for s in (cff, bib, guide)), name)
        require(p["byline"] in guide, name)
        if history:
            git("merge-base", "--is-ancestor", first, head)
        require("paper.pdf" in p["files_sha256"], name)
        for filename, expected in p["files_sha256"].items():
            require(filename in {"paper.pdf", "paper.tex", "lean.zip", "check.py", "checks.py"},
                    filename)
            relative = f"{folder}/{filename}"
            current = (ROOT / relative).read_bytes()
            require(hashlib.sha256(current).hexdigest() == expected, relative)
            if history:
                require(git("show", f"{head}:{relative}") == current, relative)
                if filename == "paper.pdf":
                    require(git("show", f"{first}:{relative}") == current, first)
            files += 1
    lower = CERTS / "m031-032"
    upper = CERTS / "m033"
    common = {"check.py", "check.json"}
    check_sums(lower, common | {"designs.json", "verify-t26.py"})
    check_sums(upper, common)
    print(f"Verified {len(PAPERS)} citations, {files} edition files and 6 certificate files.",
          flush=True)
    if history:
        print("Verified both push snapshots and PDF ancestry in the local Git history.", flush=True)
    if replay:
        for directory in (lower, upper):
            output = subprocess.check_output([sys.executable, "-IB", "check.py"], cwd=directory)
            require(output == (directory / "check.json").read_bytes(), directory)
            print(f"{directory.name} finite output matches check.json.", flush=True)
        subprocess.run([sys.executable, "-IB", "verify-t26.py"], cwd=lower, check=True)


def check_sums(directory, names):
    remaining = names.copy()
    for line in (directory / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        expected, name = line.split("  ", 1)
        require(name in remaining, name)
        require(hashlib.sha256((directory / name).read_bytes()).hexdigest() == expected, name)
        remaining.remove(name)
    require(not remaining, f"{directory} inventory")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--history", action="store_true", help="also compare the named Git snapshots")
    parser.add_argument("--replay", action="store_true", help="also execute the two finite checkers")
    args = parser.parse_args()
    verify(args.history, args.replay)
