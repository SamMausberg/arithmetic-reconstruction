"""Check PDF destinations, contents, labels, citations, and page text for this edition."""
import csv
import hashlib
import re
from collections import Counter
from pathlib import Path

import fitz

ROOT = Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT / "audit" / (name + ".csv")).open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def check(condition, *context):
    if not condition:
        raise ValueError(context)


def verify(short, rasters=False):
    stem = "Finite-witnesses" if short else "Arithmetic-reconstruction"
    path = ROOT / (stem + ".pdf")
    pdf = fitz.open(path)
    title = "Finite witnesses and limiting rank" if short else "Arithmetic reconstruction"
    check(pdf.metadata["title"] == title and pdf.metadata["author"] == "Samuel Mausberg",
          stem, "Unexpected PDF metadata")
    check(pdf[0].get_text().startswith(title + "\nSamuel Mausberg\n"), "Title or byline", stem)
    credit = "OpenAI models were used in the development of the arguments, paper, and formalization."
    acknowledgments = []
    names = pdf.resolve_names()
    # This is an immutable PDF. Resolving the name tree once saves a traversal per link.
    pdf.resolve_names = lambda: names
    pages = rows("pages/Extract-pages" if short else "pages/Book-pages")
    check(len(pages) == len(pdf), stem, "page count")
    print(stem, len(pdf), "pages,", len(names), "destinations")
    print("SHA256", hashlib.sha256(path.read_bytes()).hexdigest())
    for _, title, page in pdf.get_toc():
        check(1 <= page <= len(pdf), title, page)
    witness = rows("Witness-labels")
    for r in witness:
        target = r["PDF destination"]
        check(names[target]["page"] + 1 == int(r["Extract page" if short else "Book page"]), r)
    chapters = {"chapter." + r["Chapter"]: int(r["Book page"]) for r in rows("Chapters")}
    if short:
        contents = {k: names[k]["page"] + 1 for k in chapters if int(k.split(".")[1]) >= 105}
        for k in ("section.2.5", "section.12.3", "section.28.4"):
            contents[k] = names[k]["page"] + 1
    else:
        contents = chapters
        for r in rows("history/Labels") + rows("Results"):
            key = r["PDF destination"]
            if not key:
                check(r.get("Kind") in ("proof", "corollary*"), r)
                continue
            check(names[key]["page"] + 1 == int(r["Page"]), r)
    statements = {(r["File"], r["Line"]): r for r in rows("Results") if r["Number"]}
    proof_index = rows("Proof-index")
    for row in proof_index:
        address = row["TeX"].split("#L")
        result = statements[tuple(address)]
        check(names[result["PDF destination"]]["page"] + 1 == int(row["Extracts" if short else "Book"]),
              "Proof index destination", row)
    refs = ROOT / "manuscript" / ("references-witnesses.tex" if short else "references.tex")
    keys = re.findall(r"\\bibitem\{([^}]+)\}", refs.read_text(encoding="utf8"))
    numbers = {"cite." + k: str(i) for i, k in enumerate(keys, 1)}
    check(len(keys) == len(numbers), "Repeated key")
    check(set(numbers) == {k for k in names if k.startswith("cite.")}, "Reference destinations")
    register = rows("Citation-checks")
    if not short:
        for row in rows("history/bibliography"):
            if row["destination_type"] == "citation":
                check(numbers["cite." + row["destination"]] == row["reference_number"], row)
        check([(r["Number"], r["Key"]) for r in register] == [(str(i), k) for i, k in enumerate(keys, 1)],
              "Citation register order")
        check(all(r["Evidence or archive path"] and r["Comparison"] for r in register), "Missing evidence")
        earlier = rows("history/Novelty")
        check({int(r["Chapter"]) for r in earlier} == set(range(1, 105)), "Earlier comparison")
        check(all(not r["Bibliography key"] or r["Bibliography key"] in keys for r in earlier),
              "Earlier comparison key")
    else:
        check(set(keys) <= {r["Key"] for r in register}, "Extract bibliography")
    cited = Counter()
    seen_urls, toc = set(), set()
    internal = external = 0
    for no, p in enumerate(pdf, 1):
        page = pages[no - 1]
        tp = p.get_textpage()
        txt = p.get_text()
        acknowledgments.extend([no] * " ".join(txt.split()).count(credit))
        if rasters:
            pix = p.get_pixmap(matrix=fitz.Matrix(1.4, 1.4), colorspace=fitz.csGRAY, alpha=False)
            check(page["Raster SHA256"] == hashlib.sha256(pix.samples).hexdigest(),
                  "Rendered page differs from the release", stem, no, fitz.version)
        check("??" not in txt and "\ufffd" not in txt, "Unresolved text", no)
        check(int(page["Page"]) == no and page["Text SHA256"] == hashlib.sha256(txt.encode()).hexdigest(),
              "Page text differs from the edition", no)
        check(p.rect == fitz.Rect(0, 0, 612, 792), "Paper size", no)
        count = Counter()
        for link in p.get_links():
            if link["kind"] == fitz.LINK_URI:
                check(link.get("uri"), "Empty URL", no)
                seen_urls.add(link["uri"].split("#")[0])
                external += 1
                count["Web links"] += 1
                continue
            internal += 1
            count["Internal links"] += 1
            key = link.get("nameddest", "")
            check(key in names and names[key]["page"] == link.get("page", -1)
                  and 0 <= link["page"] < len(pdf), no, link)
            if key in numbers:
                text = p.get_textbox(link["from"], textpage=tp).strip()
                check(numbers[key] in re.findall(r"\d+", text), no, key, numbers[key], text)
                cited[key] += 1
            if (no == 1 if short else 4 <= no <= 7) and key in contents:
                text = p.get_textbox(link["from"], textpage=tp).strip()
                check(int(text.split()[-1]) == contents[key] == link["page"] + 1, no, key, text)
                toc.add(key)
        for k in ("Web links", "Internal links"):
            check(int(page[k]) == count[k], "Link count", no, k)
    check(acknowledgments == ([1] if short else [3]), "Acknowledgment", acknowledgments)
    print(f"Title, byline, acknowledgment and {len(proof_index)} proof index destinations checked.")
    if rasters:
        print(f"All {len(pdf)} page rasters match the release.")
    check(toc == set(contents), "Contents", set(contents) - toc)
    check(set(cited) == set(numbers), "Uncited", set(numbers) - set(cited))
    if not short:
        for row in register:
            for part in row["Manuscript links"].split(" | "):
                if part:
                    check(part in seen_urls, row["Number"], part)
    print(len(pdf.get_toc()), "bookmarks and", len(toc), "numbered contents entries checked.")
    print(internal, "internal links,", sum(cited.values()), "citation links,", len(cited),
          "distinct references,", external, "external links.")
    pdf.close()


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rasters", action="store_true", help="Compare all greyscale page hashes")
    args = parser.parse_args()
    verify(False, args.rasters)
    verify(True, args.rasters)
    print("External URLs were checked for inclusion, without testing remote availability.")
    print("PASS")
