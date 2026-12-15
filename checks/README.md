# Finite calculations

Run `make setup` and `make examples` from the repository root. [The chapter checks](run.sh) reproduce the numerical and symbolic computations for Chapters 1–104. The numbered directories refer to the [earlier papers and revisions](../audit/history/Chapter-origins.csv).

[The second collection](witnesses/run.py) uses only the Python standard library. Run `python3 checks/witnesses/run.py` for the shorter tests, or append `--all`. Leave assertions enabled. The script reconstructs the graph data in a temporary directory.

| Calculation | Source |
| --- | --- |
| Three subspace intervals in the binary space of dimension three | [All 50,116 unordered triples](witnesses/three_subspaces.py) |
| Fitting ranks of the 94- and 922-vertex graphs | [94 vertices](witnesses/verify94.py) · [922 vertices](witnesses/verify_universal.py) |
| Ordinary and orthogonal fits | [Graphs](witnesses/haemers.py) · [Block products](witnesses/check_corners.py) |
| Errors of the partial permutations | [Fibonacci matrices](witnesses/check_fibonacci.py) |
| Triples and exact sequences on a cubic | [Integer arrays](witnesses/elliptic.py) · [Elementary steps](witnesses/elliptic_steps.py) · [Weierstrass models](witnesses/curves/elliptic_fields.py) |
| Products of point ideals, including tangencies | [Prime fields](witnesses/curves/chord_ideals.py) · [Infinitesimal lifts in characteristic two](witnesses/curves/chord_extension.py) |
| Further tests | [Array prefixes](witnesses/prefix) · [Tensor products](witnesses/tensor) · [Filtrations](witnesses/arithmetic) |

For the 94-vertex graph, the three anchor blocks form an identity matrix of order $3N$. Add the last row and column of the $HB=1$ test. After eliminating the anchor columns the only remaining entry is $-1$. This gives a unit minor of order $3N+1$ in the constructed fitting. The [lower bound for every fitting](../lean/Arithmetic/Rank/Ternary/Tri94.lean#L56) is a separate argument.

`make extended` checks the exact sequences on all smooth Weierstrass equations over the fields of orders 2, 3 and 5 and a sample over the field of order 7. The independent test of the ideal products runs over all smooth equations in each of the four fields.

[Chapter transcript](../audit/runs/Chapters.txt) · [Witness transcript](../audit/runs/Witnesses.txt) · [Larger field tests](../audit/runs/Extended.txt) · [Proof index](../lean/Proof-index.md)

For interactive examples, download and open the [rank experiment](experiments/Rank-experiment.html) or the [field experiment](experiments/Field-experiment.html) in a browser.
