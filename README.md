# Arithmetic reconstruction

Samuel Mausberg

[Book](Arithmetic-reconstruction.pdf) · [Finite witnesses and limiting rank](Finite-witnesses.pdf) · [Twenty results](manuscript/Results.md) · [Contents](manuscript/README.md)

**The fractional Haemers bound need not be attained.** For [one graph on 94 vertices](checks/witnesses/G94.json), the minimum fitting rank is $3N+1$ at every positive block size $N$ over every field. Thus the ratios $3+1/N$ tend to three but never equal it. This answers a [question of Bukh and Cox](https://arxiv.org/pdf/1802.00476v2#page=16).

Index the block rows and columns by the vertices. Put $I_N$ on the diagonal and zero blocks at nonedges. If $r_N$ is the least rank of such a matrix, the fractional Haemers bound is $\inf_{N\ge 1}r_N/N$.

[Theorem 108.3](manuscript/chapters/witnesses/ternary.tex#L262) · [Lean proof](lean/Arithmetic/Rank/Ternary/Tri94.lean#L72)

## Selected results

- **[Deciding attainment](manuscript/chapters/witnesses/time.tex#L13).** Over each fixed field the problem is $\Sigma^0_2$-complete. Under the promise that the bound equals a [fixed rational number above two](manuscript/chapters/witnesses/strict.tex#L53), the problem is complete among recursively enumerable problems.
- **[Possible values](manuscript/chapters/witnesses/witnesses.tex#L91).** The bound can be transcendental or have any prescribed algebraic fractional part. Each example works over every field.
- **[Exact reduction](manuscript/chapters/witnesses/witnesses.tex#L64).** Let $m_N$ be the least rank of an integer polynomial matrix under substitution of $N\times N$ matrices for its noncommuting variables. One graph has $r_N=bN+m_N$ for all sizes and fields, with the same integer $b$.
- **[Projective rank](manuscript/chapters/witnesses/orth.tex#L143).** A graph on 416 vertices has projective rank six. No finite-dimensional representation attains it.
- **[Matrix completion](manuscript/chapters/connectivity23.tex#L25).** A $2d^2$-vertex-connected bipartite observation graph determines a generic complex rank-$d$ matrix uniquely among matrices of rank at most $d$, for $d\ge 2$.
- **[Factor analysis](manuscript/chapters/factors16.tex#L73).** The sharp principal submatrix size for testing membership in the Gaussian $m$-factor model with positive diagonal noise is $\lfloor(m+3)^2/4\rfloor$.
- **[Typical ranks](manuscript/chapters/typical21.tex#L10).** For every $k\ge 2$, there is a pattern with exactly $k$ typical real completion ranks. This gives the family sought by [Bernstein, Blekherman and Sinn](https://arxiv.org/pdf/1802.09513v2#page=4).
- **[Rota’s basis conjecture](manuscript/chapters/witnesses/rota-constants.tex#L8).** The conjecture holds for $n$ bases of rank $n$ if every set of at most $\lceil63n/64\rceil$ labelled occurrences is independent.

[Related work](audit/Sources.md) · [Lean proofs and scope](lean/README.md) · [Finite checks](checks/README.md) · [Build](tools/README.md) · [Download](https://github.com/SamMausberg/arithmetic-reconstruction/releases/latest)
