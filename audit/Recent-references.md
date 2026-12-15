# Selected recent references

The [bibliography](../manuscript/references.tex) gives the editions used in the book. These notes identify the inputs to a few arguments where the choice of model, field or exponent matters. The formal statements linked below belong to the cited authors. The [local Lean audit](../lean/README.md) covers this repository only.

## Arithmetic circuits

The [repetition argument](../manuscript/chapters/repetitions14.tex#L107) first bounds $L_K(n)$, the circuit size of the Hamiltonian cycle polynomial, in terms of the number of possible sets of repeated variables. The lower bound for $L_K(n)$ enters only after that comparison.

- [OpenAI, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Circuit-lower-bounds-for-Hamiltonian-cycle-and-the-permanent-November-24-2026/paper.pdf) gives a bound of order $\exp(c(\log n)^2/(\log\log n)^2)$, even for limits of the degree-$n$ component. The [formalization notes](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/379.md) report a superpolynomial exact bound without this rate. The book uses the paper for the quantitative estimate.
- [Claude (Anthropic), Theorems 1.1 and 1.4](https://hexagonmath.org/pdf/2611.00954v1) give the exponent $c(\log_2 n)^{1/3}$ in a power of $n$. See the separate [exact and approximate statements](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/vp-vnp/Statement.lean). Both papers cover Hamiltonian cycle in all characteristics. The corresponding permanent bounds exclude characteristic two, where the permanent equals the determinant.

The circuit inputs concern polynomial identities. Agreement on Boolean assignments allows distinct monomials to have the same support. The [decision problem](../manuscript/chapters/critical23.tex) keeps this distinction. These results do not resolve P versus NP.

## Counting assignments

[OpenAI, Theorem 1.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-Exponential-Time-Hypothesis-is-False-October-25-2026/paper.pdf) treats fixed clause width. The [time estimate for completion](../manuscript/chapters/critical23.tex#L649) uses the paper’s exponents $O(n\log\log n/\sqrt{\log n})$ and, at linear clause density, $O(n/\sqrt{\log n})$. The [formal scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/378.md) gives $O(n(\log\log n)^2/\sqrt{\log n})$ up to polynomial factors in the input length.

[Claude (Anthropic), Theorem 1](https://hexagonmath.org/pdf/2610.00577v1) also bounds the exponent in terms of the number $m$ of clauses by $O(km/\sqrt{\log m})$. The [formal statement](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/eth/MainResults.lean) requires distinct clauses and counts the variables that occur. Duplicate clauses may be removed. Each omitted free variable contributes a factor of two to the count. The [sparse Hamiltonian cycle application](../manuscript/chapters/repetitions14.tex#L252) retains [Tulsyan’s hypothesis (HA)](https://hexagonmath.org/pdf/2610.00672v1).

## Tensor geometry

The [lifting argument](../manuscript/chapters/lifts23.tex#L32) uses the mean width of a shared label from [OpenAI, Theorem 5.3](https://raw.githubusercontent.com/openai/math/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), and the swap and force arguments from [Lemma 2.3 and Proposition 2.4](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026/paper.pdf). The Fourier calculation assumes that the field contains the required roots of unity and that the common order is invertible.

[Arithmetic tensor geometry, Theorem 8.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) assumes an even modulus. The paper is dated 9 December and was released on 11 December. Chapter 78 explains the passage to odd primes and ramified primes. The related [simultaneous comparison, Theorem 1.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf), released on 14 December, is not needed for that passage.

In [Chapter 67](../manuscript/chapters/parallel22.tex#L568) the power of the largest character degree is $(\omega-2)/(\omega+4)$. Substitution of [OpenAI’s value $\omega=9/4$, Theorem 1.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-matrix-multiplication-exponent-is-nine-fourths-November-24-2026/paper.pdf) gives $1/25$.

## Rational solutions and arrays of bases

For systems over the rationals, the undecidability input is available from [OpenAI](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Hilberts-tenth-problem-over-the-rational-numbers-October-6-2026/main.pdf) or [Bhargava and Burungale, Corollary 1.2(3)](https://arxiv.org/abs/2611.16130v2). The reductions to [interleavings](../manuscript/chapters/interleavings21.tex#L615) and [rational matrix completion](../manuscript/chapters/graphs21.tex#L453) are given separately.

For the [unknown final basis](../manuscript/chapters/witnesses/rota-normals.tex#L46), [Ercan, Proposition 37](https://arxiv.org/abs/2612.11136v1) gives the determinant estimate for an invertible matrix. The text treats the singular case and constructs the matrix used in the estimate. See [Wu and Peng, §4](https://doi.org/10.5281/zenodo.24991800) on integral closure and [Uyar, Theorem 12.1](https://doi.org/10.5281/zenodo.25128724) on rank five. For three exceptional bases the comparison uses [Schubr, Lemma 13 and Proposition 14](https://doi.org/10.5281/zenodo.25114224).

[Related work](Sources.md) · [Citation register](Citation-checks.csv) · [Sources of the added chapters](history/Note-sources.md)
