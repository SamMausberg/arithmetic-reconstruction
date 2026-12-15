# Lean proofs

For the book's first fourteen parts, use the [chapter guide](Original-chapters.md). For the three added sections and Parts XV–XVIII, use the [result index](Proof-index.md). It pairs printed numbers with the TeX and Lean source. The [subject guide](Topics.md) groups the principal files by construction.

For example, [Theorem 108.3](../manuscript/chapters/witnesses/ternary.tex#L262) is on page 926 of the book and page 26 of the extracts. The proof in [Tri94](Arithmetic/Rank/Ternary/Tri94.lean#L45) counts the vertices, proves the minimum rank at every positive size, then takes the infimum. The quantifiers in [the final statement](Arithmetic/Rank/Ternary/Tri94.lean#L72) put the graph before the field. The same graph works over every field.

[Theorem 3.3](../manuscript/chapters/coordinate20.tex#L191) gives the coordinate cost of three subspace intervals. The proof starts with [the two factor maps and three sets of coordinates](Arithmetic/Arrangements/Triples/TripleAxes.lean#L90). It proves the [criterion for finite cost](Arithmetic/Arrangements/Triples/TripleCost.lean#L49) and the [minimum formula](Arithmetic/Arrangements/Triples/TripleCost.lean#L73). For Theorem 3.4 the [equality of the two minima](Arithmetic/Arrangements/Triples/TripleBlocks.lean#L79) is formalized. The passage from pencil rank to the first minimum is proved in the book.

[Theorem 115.1](../manuscript/chapters/witnesses/elliptic.tex#L48) treats a general smooth Weierstrass equation in degrees at least four. [The formal list criterion](Arithmetic/Arrangements/Curves/ElmTotal.lean#L25) uses a short equation with additional hypotheses in degree four. For the general equation, [the ideal products](Arithmetic/Arrangements/Curves/PointChord.lean#L90) and the [kernel calculation](Arithmetic/Arrangements/Curves/PointIdeal.lean#L135) have separate proofs. The proof index records the scope at each statement.

## Build

Run `make setup` at the repository root. Use `make lake` for an ordinary incremental build, or `make proofs JOBS=3` for a fresh verification. Lower the number of workers if memory is limited. With the pinned toolchain already on your path, the corresponding commands in this directory are

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build
bash verify.sh -j 3
```

[Arithmetic.lean](Arithmetic.lean) imports every local development. Names under `Arithmetic/` follow the directories, so a new file `Arithmetic/Rank/Profiles/Example.lean` has import name `Arithmetic.Rank.Profiles.Example`. Add its import to the joint file. Keep theorem names and their namespaces independent of the path. Run `python3 verify.py --inventory` to check reachability and proof markers without compiling.

## Verification

[The verifier](verify.py) checked the package revisions against [the manifest](lake-manifest.json). It built the local modules in a new directory with warnings treated as errors, excluding old project build products from the search path. It compared the exported graphs with [G94](../checks/witnesses/G94.json) and [G922](../checks/witnesses/G922.json). The seven resolution traces are in [Traces](Traces).

[The declaration check](tools/Collect.lean.in) follows the transitive dependencies of the imported declarations. The only axioms found were `propext`, `Classical.choice` and `Quot.sound`. The audit rejects `sorry`, `admit`, new axioms and native proof shortcuts. The count of 50,832 theorem constants includes private and compiler-generated proofs. It cannot be compared with the number of named statements in the manuscript.

| Record | Contents |
| --- | --- |
| [Verification](audit/Verification.json) | Compiler, Mathlib revision, totals and axioms |
| [Inputs](audit/Inputs.csv) | SHA-256 hashes of sources, pins, traces and collector |
| [Modules](audit/Modules.csv) | Declarations and theorem constants per module |
| [Statements](audit/Statements.csv) | Lean's printed types, including all hypotheses |
| [Origins](Origins.csv) | Paths and hashes before and after integration |

The release records are in `audit/`. A fresh run writes to `build/audit/`. The full type table is large. To locate a declaration in the source, use the guide links or run `git grep -n 'theorem fundamental_period' -- Arithmetic` in this directory.
