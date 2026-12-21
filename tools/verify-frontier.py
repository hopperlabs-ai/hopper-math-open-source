"""Check the 21 December 2026 studies offline. Use --examples to execute the checkers."""
import argparse
import hashlib
import json
import re
import runpy
import subprocess
import sys
import zipfile
from datetime import datetime
from html.parser import HTMLParser
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent.parent
EDITION = "2026-12-21/v1"
TOP = ROOT / "releases" / EDITION
PROOFS = ROOT / "proofs" / EDITION
COUNTS = {"width": 1129, "annulus": 1467, "surface": 919, "entropy": 262}
LIBRARY = "56a005855ea17e0b0958f73ec801ae140b0a1679"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


class Page(HTMLParser):
    def __init__(self, raw):
        super().__init__()
        self.ids = set()
        self.links = []
        self.canonical = []
        self.tours = self.canvases = 0
        self.feed(raw.decode("utf-8"))
        self.close()

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        if "id" in attrs:
            ident = attrs["id"]
            check(ident and ident not in self.ids, "Repeated identifier " + str(ident))
            self.ids.add(ident)
        if tag == "canvas":
            self.canvases += 1
        if "data-tour" in attrs:
            self.tours += 1
        if tag == "link" and attrs.get("rel") == "canonical":
            self.canonical.append(attrs.get("href"))
        for key in ("src", "href", "poster"):
            if attrs.get(key):
                self.links.append(attrs[key])
        check(tag != "style" and "style" not in attrs, "Inline styles")
        check(tag != "script" or attrs.get("src") == "scene.js", "Unexpected script")
        check(not any(key.startswith("on") for key in attrs), "Inline event handler")

    def validate(self, names, url=None):
        check(self.tours == 1 and self.canvases, "Missing tour or figure")
        check(self.canonical == ([url] if url else []), "Wrong canonical URL")
        if url:
            check({"film", "guide", "try", "proof", "credit", "downloads", "dates", "worked-example"} <= self.ids, url)
            check({"film.mp4", "paper.pdf", "lean.zip", "study.zip", "exhibit.zip", "SHA256SUMS"}
                  <= set(self.links), "Missing primary links")
        for link in self.links:
            if link.startswith("#"):
                check(link[1:] in self.ids, "Missing fragment " + link)
            elif link.startswith(("https://", "/")):
                check(url and not link.startswith("//"), "Unexpected external target " + link)
            else:
                check(link in names, "Missing resource " + link)


def archive(path, prefix):
    result = {}
    with zipfile.ZipFile(path) as z:
        check(sum(f.file_size for f in z.infolist()) <= 48 * 1024 * 1024, path)
        for f in z.infolist():
            member = PurePosixPath(f.filename)
            check(member.parts[0] == prefix and len(member.parts) > 1 and ".." not in member.parts
                  and str(member) == f.filename and "\\" not in f.filename
                  and (f.external_attr >> 28) == 8, f.filename)
            name = member.relative_to(prefix).as_posix()
            check(name not in result, "Duplicate ZIP member")
            result[name] = z.read(f)
    return result


def verify_study(item):
    name = item["id"]
    folder = TOP / name
    proof = PROOFS / name
    files = {f.name: f.read_bytes() for f in folder.iterdir()}
    check({d["name"] for d in item["files"]} == files.keys() - {"index.html"}, name)
    record = json.loads(files["record.json"])
    check(record.pop("schema") == "hopper-math.study.v1", name)
    check(record == {k: v for k, v in item.items() if k != "files"}, name)
    check(record["status"]["peerReview"] == "none" and record["status"]["priority"] == "provisional", name)
    check(digest(files["paper.pdf"]) == item["pdfSha256"] and files["paper.pdf"].startswith(b"%PDF-"), name)
    check(item["url"].encode() in files["CITATION.cff"], name)
    Page(files["index.html"]).validate(files, item["url"])

    timeline = record["evidenceDates"]
    stages = ["Draft", "Kernel replay"] + (["Kernel replay"] if name == "annulus" else [])
    check([d["stage"] for d in timeline] == stages + ["Literature review", "Publication"], name)
    days = [d["utc"][:10] for d in timeline]
    check(days == sorted(days) and days[-1] == item["posted"] == record["status"]["literatureChecked"], name)
    seen = [datetime.strptime(t["utc"], "%Y-%m-%dT%H:%M:%SZ") for t in timeline if t["stage"] == "Kernel replay"]
    check(seen == sorted(set(seen)) and all(d.date().isoformat() == item["posted"] for d in seen), name)
    check(all(t["utc"].encode() in files["index.html"] for t in timeline), name)
    check((ROOT / "LICENSES/MIT.txt").read_bytes().splitlines()[2] in (proof / "build.sh").read_bytes(), name)

    lean = record["lean"]
    check(lean["recorded"] == item["posted"] == "2026-12-21", name)
    check(lean["mathlib"] == LIBRARY and lean["kernelReplay"] and lean["negativeControlRejected"], name)
    check(set(lean["axioms"]) == {"Classical.choice", "propext", "Quot.sound"}, name)
    check(set(lean["modules"]) == {p.stem for p in proof.glob("*.lean")}, name)
    total = 0
    for module, m in lean["modules"].items():
        src = (proof / (module + ".lean")).read_bytes()
        check(digest(src) == m["sha256"] and m["leanchecker"], module)
        check(set(m["axioms"]) <= set(lean["axioms"]) | {"none"}, module)
        check(len(re.findall(rb"^#print axioms ", src, re.M)) == m["declarations"], module)
        total += m["declarations"]
    check(total == lean["declarations"] == COUNTS[name], name)
    check([a["name"] for a in lean["anchors"]] == lean["theorems"] and lean["theorems"], name)
    for a in lean["anchors"]:
        check(a["file"] in {p.name for p in proof.glob("*.lean")}, name)
        lines = (proof / a["file"]).read_text(encoding="utf8").splitlines()
        check("#print axioms " + a["name"] in lines, a["name"])
        check(a["name"].split(".")[-1] in lines[a["line"] - 1], a["name"])
        check(a["url"].endswith("/" + a["file"] + "#L" + str(a["line"])), a["name"])

    scene = archive(folder / "exhibit.zip", "exhibit")
    portable = archive(folder / "study.zip", name)
    licenses = {"LICENSES/" + n for n in ["CC-BY-4.0.txt", "MIT.txt"]}
    check(set(scene) == {"index.html", "scene.js", "style.css"} | licenses, name)
    Page(scene["index.html"]).validate(scene)
    for n in licenses:
        check(scene[n] == portable[n] == (ROOT / n).read_bytes(), n)
    for n in scene.keys() - licenses:
        check(portable["exhibit/" + n] == scene[n], n)
    for n in ["style.css", "scene.js"]:
        check(files[n] == scene[n], n)
    for f in proof.iterdir():
        check(portable["lean/" + f.name] == f.read_bytes(), f.name)
    for n in ["paper.pdf", "paper.tex", "record.json", "CITATION.cff", "film.mp4", "captions.vtt",
              "poster.jpg", "check.py", "film.json", "render.mjs"]:
        check(portable[n] == files[n], n)
    checksums = portable.pop("SHA256SUMS")
    expected = "".join(digest(data) + "  " + n + "\n" for n, data in sorted(portable.items()))
    check(checksums == expected.encode(), name + " package checksums")

    film = json.loads(files["film.json"])
    cues = [s[0] for s in film["steps"]]
    check(film["id"] == name and film["duration"] == item["duration"] and cues[0] == 0
          and sorted(set(cues)) == cues and cues[-1] < film["duration"], name)
    check(files["film.mp4"][4:8] == b"ftyp" and files["poster.jpg"][:2] == b"\xff\xd8", name)
    captions = files["captions.vtt"].decode("utf-8")
    check(captions.startswith("WEBVTT\n") and captions.count(" --> ") == len(cues), name)
    for _, heading, text in film["steps"]:
        check(heading + "\n" + text + "\n" in captions, name)
    print(f"OK · {name} · {total} named declarations · {len(cues)} chapters", flush=True)


def verify_tour():
    """The web model and both downloads must carry exactly the same timing fix."""
    [update] = json.loads((ROOT / "catalog.json").read_bytes())["visualizationUpdates"]
    target = "visualizations/width/v1.0.1"
    check((update["path"], update["id"], update["version"], update["date"], update["appliesTo"])
          == (target, "width", "1.0.1", "2026-12-21", "releases/" + EDITION), "Unexpected update")
    base, current = TOP / "width", ROOT / target
    names = {"scene.js", "study.zip", "exhibit.zip", "SHA256SUMS"}
    check(set(update["sha256"]) == names, "Update inventory")
    for name in names:
        path = current / name
        check(not path.is_symlink() and digest(path.read_bytes()) == update["sha256"][name], name)

    corrected = (current / "scene.js").read_bytes()
    original = (base / "scene.js").read_bytes()
    before = b"const s=(now-start)/1000;"
    after = (b"// The first frame can carry a timestamp earlier than the click.\n"
             b" const s=Math.max(0,(now-start)/1000);")
    check(original.count(before) == 1 and original.replace(before, after) == corrected, "Unexpected model changes")

    for file, prefix, script in [("exhibit.zip", "exhibit", "scene.js"),
                                 ("study.zip", "width", "exhibit/scene.js")]:
        expected = archive(base / file, prefix)
        expected[script] = corrected
        if file == "study.zip":
            del expected["SHA256SUMS"]
            expected["SHA256SUMS"] = "".join(
                digest(b) + "  " + n + "\n" for n, b in sorted(expected.items())).encode()
        check(archive(current / file, prefix) == expected, "Unexpected archive changes in " + file)

    active = {p.name: (current / p.name if p.name in names else p) for p in base.iterdir()
              if p.name not in {"SHA256SUMS", "index.html"}}
    expected_sums = "".join(digest(p.read_bytes()) + "  " + n + "\n" for n, p in sorted(active.items()))
    check((current / "SHA256SUMS").read_bytes() == expected_sums.encode(), "Width download checksums")
    print("OK · width model 1.0.1 · checked script and both offline downloads")


def examples():
    # Fixed commands only. No execution of metadata, downloaded dependencies or extracted programs.
    args = {"width": [str(PROOFS / "width/Width.lean")],
            "annulus": ["--table", str(PROOFS / "annulus/CheckedTable.lean")]}
    for name in COUNTS:
        subprocess.run([sys.executable, "-IB", str(TOP / name / "check.py"), *args.get(name, [])],
                       cwd=TOP / name, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", action="store_true", help="also run the four Python checks")
    opts = parser.parse_args()
    runpy.run_path(str(ROOT / "tools/verify.py"))["verify"](ROOT)
    records = json.loads((TOP / "results.json").read_bytes())["results"]
    check(len(records) == len(COUNTS) and {r["id"] for r in records} == COUNTS.keys(), "Study inventory")
    for record in records:
        verify_study(record)
    verify_tour()
    if opts.examples:
        examples()
    print("Checks complete. To replay the Lean proofs, see REPRODUCE.md.")
