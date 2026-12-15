# Guide to the records

For the mathematical statements, start with [twenty results](../manuscript/Results.md) or the [chapter list](../manuscript/README.md). [Verification](Verification.txt) gives the scope of the checks on this edition.

| Record | What it contains |
| --- | --- |
| [Chapters](Chapters.csv) | Chapter number, title, part and starting page in each PDF |
| [Chapter files](Chapter-files.csv) | TeX sources in reading order, with one row per input |
| [Results](Results.csv) | Statement and proof environments, locations and source digests |
| [Proof index](Proof-index.csv) | Printed numbers, pages, Lean declarations and scope for the added sections |
| [Figures](Figure-index.csv) | TikZ sources, page numbers and bounding boxes |
| [Book pages](pages/Book-pages.csv) and [extract pages](pages/Extract-pages.csv) | Page dimensions, ink bounds, links, text and raster digests |
| [Citation register](Citation-checks.csv) | Bibliography numbers, keys, editions and the basis of each comparison |
| [Labels](Witness-labels.csv) | Original and current locations of the added material |

A blank extract page means that the chapter is absent from the extracts. For Chapters 2, 12 and 28 the extract contains one section each. In the proof index, TeX paths start at the repository root and Lean paths start at [lean](../lean). The [readable index](../lean/Proof-index.md) links to each source.

[How the papers fit together](Integration.md) · [Related work](Sources.md) · [Build instructions](../tools/README.md) · [Check transcripts](runs) · [Original files](history/README.md)
