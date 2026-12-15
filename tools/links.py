"""Check local links, chapter and proof tables, and the diagram register."""

import csv
import re
from functools import cache
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
AUDIT = ROOT / "audit"
LEAN = ROOT / "lean"
LINK = re.compile(r"\[([^\]\n]*)\]\(([^\s)]+)\)")
LINE = re.compile(r"L([0-9]+)(?:-L([0-9]+))?")
csv.field_size_limit(32 * 1024 * 1024)


def require(ok, *where):
    if not ok:
        raise ValueError(*where)


@cache
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def check_address(parent, url):
    parts = urlsplit(url)
    if parts.scheme or parts.netloc:
        return None
    path = (parent / unquote(parts.path)).resolve()
    require(path.is_relative_to(ROOT) and path.exists(), parent, url)
    if parts.fragment and path.suffix in {".lean", ".tex", ".py"}:
        match = LINE.fullmatch(parts.fragment)
        require(match, parent, url)
        i, j = int(match[1]), int(match[2] or match[1])
        require(1 <= i <= j <= len(lines(path)), "Line number", parent, url)
        require(lines(path)[i-1].strip(), "Empty line", parent, url)
    return path


def tables(directory):
    for path in sorted(directory.glob("*.csv")):
        with path.open(encoding="utf-8-sig", newline="") as stream:
            reader = csv.reader(stream, strict=True)
            cols = next(reader)
            require(len(set(cols)) == len(cols) and all(c.strip() for c in cols), path, cols)
            n = 0
            for n, row in enumerate(reader, 1):
                require(len(row) == len(cols) and any(row), path, reader.line_num)
            require(n > 0, path, "Empty table")
            yield path


@cache
def rows(name):
    with (AUDIT / (name + ".csv")).open(encoding="utf-8-sig", newline="") as stream:
        return list(csv.DictReader(stream))


def guides():
    count = total = 0
    for folder in (ROOT, ROOT / "manuscript", LEAN, ROOT / "tools", ROOT / "checks",
                   AUDIT, AUDIT / "history"):
        for path in sorted(folder.glob("*.md")):
            total += 1
            for line in lines(path):
                for label, url in LINK.findall(line):
                    target = check_address(folder, url)
                    if not target:
                        continue
                    count += 1
                    if target.suffix == ".lean" and "#L" in url and label.startswith("`"):
                        name = label.strip("`").split(".")[-1]
                        position = int(url.split("#L")[1].split("-")[0])
                        body = lines(target)[position-1]
                        require(name in body, "Lean declaration", path, label, url, body)
    print(f"{count} local links in {total} Markdown files checked.")


def statements():
    results = {(r["File"], r["Line"]): r for r in rows("Results") if r["Number"]}
    index = rows("Proof-index")
    registered = {r["PDF destination"]: r for r in rows("Witness-labels")}
    displayed = [line for line in lines(LEAN / "Proof-index.md") if line.startswith("| [")]
    require(len(index) == len(displayed), "Proof guide row count")
    for entry, line in zip(index, displayed, strict=True):
        ref = entry["TeX"]
        check_address(ROOT, ref)
        file, first = ref.split("#L")
        result = results[file, first]
        require(entry["Result"] == result["Number"] and entry["Kind"] == result["Kind"]
                and entry["Book"] == result["Page"], entry)
        require(line.startswith(f'| [{entry["Result"]}](../{ref}) | {entry["Book"]} | '
                                f'{entry["Extracts"]} | {entry["Title"]} |'), entry)
        label = registered.get(result["PDF destination"])
        if label:
            require(label["Extract page"] == entry["Extracts"], entry)
        references = [s for s in entry["Lean entry points"].split("; ") if s]
        require([u for _, u in LINK.findall(line) if u.startswith("Arithmetic/")] == references,
                "Proof guide does not match CSV", entry)
        for address in references:
            check_address(LEAN, address)
    print(f"{len(index)} proof index entries agree with their sources and guide.")


def highlights():
    """Check the printed numbers and page citations in the short reading guide."""
    results = {r["File"] + "#L" + r["Line"]: r for r in rows("Results") if r["Number"]}
    guide = lines(ROOT / "manuscript/Results.md")
    statements = 0
    addresses = 0
    for i, ln in enumerate(guide):
        if not ln.startswith("**"):
            continue
        statements += 1
        refs = re.findall(r"\[([0-9]+\.[0-9]+)\]\(([^)]+)\), p\. ([0-9]+)", guide[i+1])
        require(refs, "Missing source", ln)
        for number, url, page in refs:
            row = results["manuscript/" + url]
            require(row["Number"] == number and row["Page"] == page, number, page, row)
            addresses += 1
    require(statements == 20, "Result guide size", statements)
    for label, url in LINK.findall("\n".join(lines(ROOT / "README.md"))):
        if ".tex#L" not in url:
            continue
        require(url in results, "README statement", label, url)
        if label.startswith("Theorem "):
            require(label == "Theorem " + results[url]["Number"], label, url)
    print(f"{statements} highlights, {addresses} printed page citations and README theorem links checked.")


def diagrams():
    index = rows("Figure-index")
    seen = set()
    for row in index:
        path = check_address(ROOT, row["Source"])
        end = int(row["End line"])
        require((path, end) not in seen, row)
        seen.add((path, end))
        require(r"\end{tikzpicture}" in lines(path)[end-1], row)
        if row["Status"] == "In book":
            require(0 < int(row["Book page"]) <= len(rows("pages/Book-pages")), row)
            require(0 <= float(row["Left"]) < float(row["Right"]) <= 612 and
                    0 <= float(row["Top"]) < float(row["Bottom"]) <= 792, row)
    actual = {(path, n) for path in (ROOT / "manuscript").rglob("*.tex")
              if "build" not in path.relative_to(ROOT).parts
              for n, line in enumerate(lines(path), 1) if r"\end{tikzpicture}" in line}
    require(actual == seen, "Diagram coverage", actual ^ seen)
    print(f"{len(index)} diagram sources checked.")


if __name__ == "__main__":
    paths = [p for d in (AUDIT, AUDIT / "pages", AUDIT / "history", LEAN, LEAN / "audit")
             for p in tables(d)]
    print(f"{len(paths)} CSV tables parsed with the expected number of fields in every row.")
    guides()
    statements()
    highlights()
    diagrams()
