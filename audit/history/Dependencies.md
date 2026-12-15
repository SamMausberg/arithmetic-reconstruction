# Which conclusions use external results?

> This report covers the 14 December edition, Chapters 1–104. See [the integration notes](../Integration.md) for the present edition.

The references at each use distinguish an application of a theorem in the literature from the calculation made in the book. These distinctions matter most for four recent inputs. The scope notes below compare statements as available on 14 December 2026. We did not compile the external projects or verify the underlying preprints in full.

**Polynomial identity versus evaluation.** In Chapters 81, 84 and 85, look for the step that substitutes for the variables or takes a coefficient of an alleged small circuit. The result of that step is a circuit for a specified polynomial. The contradiction requires the corresponding *formal polynomial* lower bound. The [reported formal scope for family 379](https://github.com/openai/math/blob/main/lean/docs/379.md) includes superpolynomial exact circuit size for directed Hamiltonian cycle over every field and permanent outside characteristic two. The quantitative bound for one degree of a border computation uses the paper statement. Neither the evaluation of a Boolean predicate nor an assertion of hardness for finding witnesses follows from equality of formal coefficients alone.

**Width and running time.** A reduction to counting solutions of a CNF must account for width, variables, repetitions and the input encoding. The [reported formal scope for family 378](https://github.com/openai/math/blob/main/lean/docs/378.md) treats exact counting at fixed width. With encoding length $L$ its displayed running time is
$$
  \operatorname{poly}(L)2^{O_k(n(\log\log n)^2/\sqrt{\log n})}.
$$
For the bound with a single factor of $\log\log n$, follow the paper citation at the point of use. The two estimates give the same qualitative subexponential conclusion at fixed width. The dependence on $k$ cannot be suppressed when $k$ grows.

**Tensor geometry.** The mean-width identity used in the discussion of integral models has a different role from the local calculation with Gaussian variables. The [arithmetic tensor geometry project](https://github.com/openai/math/blob/main/lean/docs/382.md) and the Euclidean geometry paper have different scopes. A listing of a preprint in a project does not certify each intermediate claim. For the mean-width calculation consult the Euclidean paper in the collective references.

**Rational points.** In Chapters 25 and 54, the construction with polynomial equations is the local assertion. An undecidability consequence about the rationals also requires an external input. One cited source is [Bhargava and Burungale, version 2](https://arxiv.org/abs/2611.16130v2), which states a Diophantine definition of the integers in the rationals. The local Lean development does not establish this arithmetic input.

For the supplied comparison of other formulations and exact source revisions see `2/review/24/Dependencies.md` in [Source-history.zip](Source-history.zip). Its old chapter codes are translated in [Chapter-origins.csv](Chapter-origins.csv). The current [Lean guide](../../lean/Original-chapters.md) describes each local formalization with the conditions taken as hypotheses.
