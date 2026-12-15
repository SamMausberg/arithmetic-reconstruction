# Reproducing the edition

The [book](../Arithmetic-reconstruction.pdf) and [extracts](../Finite-witnesses.pdf) are included. Run the following commands from the repository root on Linux.

```sh
make integrity
make setup
make verify
```

The build uses GNU Make, Bash, Git, a C++17 compiler, pdfLaTeX with TikZ and New TX, and either [uv](https://docs.astral.sh/uv/) or Python 3.12 with `venv` and `pip`. The release was typeset with TeX Live 2026. [Setup](setup.sh) checks the TeX packages and installs the [Python dependencies](requirements.txt) in `.venv`.

For Lean, setup uses version 4.24.0 and the Mathlib revision recorded in the [manifest](../lean/lake-manifest.json). It uses [elan](https://github.com/leanprover/elan) if available. On Linux x86-64 it can also install Lean in `.deps` using curl, GNU tar and zstd. It checks the archive digest before extraction. The first setup needs network access and several gigabytes of free space.

| Command | What it does |
| --- | --- |
| `make integrity` | Compare the distributed files with [SHA256SUMS](../SHA256SUMS). Run before editing. |
| `make verify` | Check the PDFs, references, guide links, CSV tables, source locations and proof inventory. Run the short examples. |
| `make pdf` | Build both PDFs and compare their shared labels. |
| `make contents` | Update the [chapter guide](../manuscript/README.md) and the two chapter tables. |
| `make pages` | Render all pages and check the grey levels. |
| `make rasters` | Compare every rendered page with the release using the pinned PyMuPDF version. Rendering can vary across platforms. |
| `make examples` | Reproduce the [finite calculations](../checks/README.md). |
| `make extended` | Run the larger finite-field checks on cubic curves. |
| `make lake` | Build the Lean project incrementally. |
| `make proofs JOBS=3` | Recompile every local module in an empty directory, compare the exported graphs and inspect all transitive axiom dependencies. |
| `make all` | Run `pdf`, `verify`, `pages`, `examples` and `proofs` in sequence. |

## Editing the manuscripts

With pdfLaTeX and Python available, `bash tools/build.sh` builds both documents without installing Lean. [The main file](../manuscript/Arithmetic-reconstruction.tex) reads [the chapter list](../manuscript/body.tex). Edit the [shared sections](../manuscript/chapters/witnesses) once. [The numbering script](extracts.py) takes the result numbers and references to earlier chapters from the book.

A different TeX installation can change line and page breaks. The [page registers](../audit/pages) and [source hashes](../audit/Results.csv) describe the distributed edition. After a change, review any differences before updating those records. The [Lean guide](../lean/README.md) explains how to add modules and compare a fresh audit with the release.
