"""Build the chapter guide from the TeX inputs and the two PDF name trees."""
import argparse
import csv
import io
from pathlib import Path
import re

import fitz

ROOT = Path(__file__).resolve().parents[1]
TEX = ROOT / "manuscript"
PARTS = "I II III IV V VI VII VIII IX X XI XII XIII XIV XV XVI XVII XVIII".split()
# Only these three chapters appear in part in the extracts.
SECTIONS = {2: "section.2.5", 12: "section.12.3", 28: "section.28.4"}


def pages(name):
    with fitz.open(ROOT / name) as pdf:
        return {dest: loc["page"] + 1 for dest, loc in pdf.resolve_names().items() if "page" in loc}


def table(header, rows):
    stream = io.StringIO()
    writer = csv.writer(stream, lineterminator="\n")
    writer.writerow(header)
    writer.writerows(rows)
    return stream.getvalue()


def extra_title(path):
    text = (TEX / path).read_text(encoding="utf-8")
    match = re.search(r"^\\section\{(.+)\}\\label\{[^}]+\}", text, re.M)
    if not match:
        raise ValueError(f"Missing section title in {path}")
    return re.sub(r"\\texorpdfstring\{[^{}]*\}\{([^{}]*)\}", r"\1", match[1])


def build():
    book = pages("Arithmetic-reconstruction.pdf")
    extracts = pages("Finite-witnesses.pdf")
    lines = [
        "# Contents",
        "",
        "[Book](../Arithmetic-reconstruction.pdf) · [Finite witnesses and limiting rank]"
        "(../Finite-witnesses.pdf) · [Twenty results](Results.md) · [Chapter list in CSV](../audit/Chapters.csv)",
        "",
        "The titles link to the LaTeX sources. Page numbers refer to the two PDFs. "
        "The extracts include one section each from Chapters 2, 12 and 28, "
        "followed by all of Parts XV–XVIII.",
        "",
        "[Introduction](opening.tex) · [Book references](references.tex) · "
        "[References for the extracts](references-witnesses.tex)",
    ]
    chapters, files = [], []
    body = (TEX / "body.tex").read_text(encoding="utf-8").replace(
        r"\input{body-witnesses}", (TEX / "body-witnesses.tex").read_text(encoding="utf-8"))
    divisions = list(re.finditer(r"^\\division\{([^{}]+)\}\{(\d+)\}", body, re.M))
    if len(divisions) != len(PARTS):
        raise ValueError("Unexpected part count")
    for i, division in enumerate(divisions):
        title, part = division.groups()
        if int(part) != i + 1:
            raise ValueError(f"Part {part} is out of sequence")
        lines += ["", f"## [{PARTS[i]}. {title}](openings/{part}.tex)", "",
                  "| No. | Chapter | Book | Extracts |", "| ---: | --- | ---: | ---: |"]
        end = divisions[i + 1].start() if i + 1 < len(divisions) else len(body)
        rows = re.split(r"^\\chapterhead\{[^{}]+\}\{([^{}]+)\}", body[division.end():end], flags=re.M)
        for heading, inputs in zip(rows[1::2], rows[2::2], strict=True):
            number = len(chapters) + 1
            key = f"chapter.{number}"
            page = book[key]
            other = extracts.get(SECTIONS.get(number, key), "")
            chapters.append([number, heading, PARTS[i], page, other])
            sources = [name + ".tex" for name in re.findall(r"\\input\{(chapters/[^}]+)\}", inputs)
                       if name != "chapters/witnesses/macros"]
            links = []
            for order, path in enumerate(sources, 1):
                if not (TEX / path).is_file():
                    raise FileNotFoundError(path)
                files.append([number, order, "manuscript/" + path])
                caption = heading if order == 1 else extra_title(path)
                links.append(f"[{caption}]({path})")
            if not links:
                raise ValueError(f"No source for Chapter {number}")
            lines.append(f"| {number} | {' · '.join(links)} | {page} | {other or '—'} |")
    sources = {p.relative_to(ROOT).as_posix() for p in (TEX / "chapters").rglob("*.tex")}
    sources.remove("manuscript/chapters/witnesses/macros.tex")
    if sources != {path for _, _, path in files} or len(files) != len(sources):
        raise ValueError("Unlisted or repeated chapter source")
    if len(chapters) != sum(k.startswith("chapter.") for k in book):
        raise ValueError("Chapter count differs from the book")
    if sum(bool(r[-1]) for r in chapters) != len(SECTIONS) + sum(k.startswith("chapter.") for k in extracts):
        raise ValueError("Missing extract location")
    return {
        "manuscript/README.md": "\n".join(lines) + "\n",
        "audit/Chapters.csv": table(["Chapter", "Title", "Part", "Book page", "Extract page"], chapters),
        "audit/Chapter-files.csv": table(["Chapter", "Order", "Source"], files),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check the guide without writing it")
    args = parser.parse_args()
    for relative, content in build().items():
        target = ROOT / relative
        if args.check:
            if not target.is_file() or target.read_text(encoding="utf-8") != content:
                raise SystemExit(f"Out of date: {relative}. Run make contents.")
        else:
            target.write_text(content, encoding="utf-8")
    print("The chapter guide and both tables agree with the TeX sources and PDF destinations.")
