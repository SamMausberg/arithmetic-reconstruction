# Twenty results

[Book](../Arithmetic-reconstruction.pdf) · [Contents](README.md) · [Related work](../audit/Sources.md) · [Lean guide](../lean/README.md)

The numbers link to the statements in the manuscript. Pages refer to the book. A Lean link names the part of the argument it covers.

## Fractional rank

For a graph $G$ over a field $k$, write $r_N$ for the least rank of a block matrix with diagonal blocks $I_N$ and zero blocks at nonedges. The fractional Haemers bound is $\inf_{N\ge1}r_N/N$.

**A graph with no attaining size.** One graph on 94 vertices has $r_N=3N+1$ over every field. Thus the infimum is three and is never a minimum.<br>
[108.3](chapters/witnesses/ternary.tex#L262), p. 926 · [Lean proof](../lean/Arithmetic/Rank/Ternary/Tri94.lean#L72) · [Graph data](../checks/witnesses/G94.json)

**Deciding attainment.** Over each fixed field the problem is $\Sigma^0_2$-complete. If the value is known to be a given rational $q>2$, attainment is complete among recursively enumerable problems. No computable function of the graph bounds the first attaining size when one exists. At values at most two, size one suffices.<br>
[111.5](chapters/witnesses/time.tex#L13), p. 940 · [111.8](chapters/witnesses/strict.tex#L53), p. 944 · [General problem](../lean/Arithmetic/Rank/Decidability/RankGraphComplete.lean#L41) · [Fixed value](../lean/Arithmetic/Rank/Decidability/RationalThreshold.lean#L377) · [Size bound](../lean/Arithmetic/Rank/Decidability/RationalThreshold.lean#L486) · [Scalar case](../lean/Arithmetic/Rank/Profiles/GraphThreshold.lean#L74)

**Irrational limits.** For every real algebraic $0<\alpha<1$, some graph has value $b+\alpha$ over every field, for an integer $b$. There is also a graph with the same transcendental value over every field.<br>
[105.3](chapters/witnesses/witnesses.tex#L91), p. 912 · [Algebraic values](../lean/Arithmetic/Rank/Algebraic/RankAlgebraicGraph.lean#L12) · [Transcendental value](../lean/Arithmetic/Rank/Profiles/RootNumbers.lean#L46)

**Reduction at every block size.** For an integer polynomial matrix $F$ in noncommuting variables, one graph has $r_N=bN+m_N(F)$, where $m_N$ is the minimum rank after substitution of $N$ by $N$ matrices. This holds over every field. Over a fixed field there are corresponding reductions to partial matrices and to coordinate reconstruction.<br>
[105.2](chapters/witnesses/witnesses.tex#L64), p. 912 · [Graph reduction in Lean](../lean/Arithmetic/Rank/Profiles/RootTransfer.lean#L62) · [Independent entries](../lean/Arithmetic/Rank/Profiles/HoleMatrix.lean#L88) · [Grouped decompositions](../lean/Arithmetic/Arrangements/Coordinates/SixDirections.lean#L695) · [Chapter 107](chapters/witnesses/coord.tex)

**Which sequences occur?** Up to adding $bN$, every nonnegative integer subadditive sequence with $a_0=0$ that attains its least ratio occurs as a graph profile. At a reduced rational value $t/m>2$, the possible sets of attaining sizes, with zero adjoined, are exactly $mS$ for additive submonoids $S$ of the nonnegative integers.<br>
[109.1](chapters/witnesses/integer.tex#L8), p. 930 · [109.3](chapters/witnesses/integer.tex#L87), p. 930 · [109.7](chapters/witnesses/kneser.tex#L16), p. 932 · [Graph profiles](../lean/Arithmetic/Rank/Profiles/RootProfiles.lean#L25) · [Attaining sizes](../lean/Arithmetic/Rank/Rational/KneserApplications.lean#L39)

**Projective rank.** A graph on 416 vertices has minimum orthogonal fitting dimension $6N+1$, so its complement has unattained projective rank six. More generally one can prescribe rational rates $0\le\alpha\le\beta$ up to a common integer shift, together with two additive submonoids of attaining sizes (with zero adjoined). Each size must clear the corresponding denominator. At equal rates every orthogonal attaining size must also attain the ordinary bound. These conditions suffice.<br>
[112.2](chapters/witnesses/orth.tex#L143), p. 950 · [112.6](chapters/witnesses/orth.tex#L487), p. 953 · [Obstruction in Lean](../lean/Arithmetic/Rank/Orthogonal/Signed416.lean#L663) · [Test projections](../lean/Arithmetic/Rank/Orthogonal/Signed416.lean#L624) · [Numerical conditions](../lean/Arithmetic/Rank/Orthogonal/AttainmentPair.lean#L307) · [Graph construction](chapters/witnesses/orth.tex) · [Finite checks](../checks/witnesses/haemers.py)

## Matrix completion and rigidity

**Connectivity and uniqueness.** Every $2ab$-vertex-connected bipartite graph is $(a,b)$-birigid. For $d\ge2$, connectivity $2d^2$ of the bipartite observation graph guarantees unique completion of a generic complex rank-$d$ matrix among matrices of rank at most $d$.<br>
[59.1](chapters/connectivity23.tex#L25), p. 592 · [59.2](chapters/connectivity23.tex#L101), p. 593 · [Counting estimates in Lean](../lean/Arithmetic/Foundations/Completion/Connectivity23.lean)

**Gaussian factor analysis.** With $m$ factors and positive diagonal noise, the sharp principal submatrix size for testing membership is $\lfloor(m+3)^2/4\rfloor$. For polynomial identities up to radical the sharp size is $2m+2$.<br>
[53.1](chapters/factors16.tex#L73), p. 527 · [53.8](chapters/factors16.tex#L637), p. 532 · [Membership threshold in Lean](../lean/Arithmetic/Foundations/Completion/FactorSharp16.lean#L224) · [Near equality](../lean/Arithmetic/Foundations/Completion/FactorStability.lean#L700) · [Projective rank test](../lean/Arithmetic/Foundations/Completion/Projective16.lean)

**Real completion ranks.** A rank is typical if it is the least completion rank on a nonempty open set of real data. Erase three diagonal blocks of order $t$ and the remaining $t$ diagonal entries of a matrix of order $4t$. Taking $t=(2m-1)^2$ gives exactly $m+1$ typical ranks for every $m\ge1$.<br>
[56.1](chapters/typical21.tex#L10), p. 569 · [Real obstruction in Lean](../lean/Arithmetic/Foundations/Completion/Typical21.lean) · [Incidence tests](../lean/Arithmetic/Foundations/Completion/Incidence21.lean)

**Random graphs.** If $np/\log n\to\infty$, the largest dimension in which $G(n,p)$ is generically rigid is asymptotic to $n(1-\sqrt{1-p})$ with high probability. The same asymptotic holds for global rigidity.<br>
[58.1](chapters/stars23.tex#L27), p. 579 · [58.3](chapters/stars23.tex#L147), p. 580 · [Binomial estimates in Lean](../lean/Arithmetic/Foundations/Completion/Stars23.lean) · [Loss estimates](../lean/Arithmetic/Foundations/Completion/Loss24.lean)

**Deleting one vertex.** For $n\ge3$ and $r\ge2$, suppose the remaining observations span the corresponding rank-$r$ completion matroid after each vertex deletion. They then determine the generic symmetric or skew-symmetric matrix uniquely among complex matrices of the same symmetry and rank at most $r$. In the skew-symmetric case $r$ is even.<br>
[60.1](chapters/deletion23.tex#L32), p. 600 · [Inverse block recovery in Lean](../lean/Arithmetic/Foundations/Completion/InverseBlockDeletion.lean)

**Exact and border rigidity.** Over the reals or complexes the sums of a matrix of rank at most $r$ and a matrix with at most $s$ nonzero entries fail to form a closed set exactly when $r\ge1$, $m-r,n-r\ge2$ and $1\le s<(m-r)(n-r)$ for shape $m$ by $n$. Among invertible matrices of order $2n$ with border cost $n$ at target rank $n$, the largest exact cost is $\lceil3n^2/4\rceil$.<br>
[65.1](chapters/gap22.tex#L19), p. 627 · [65.6](chapters/gap22.tex#L247), p. 630 · [Rank and covering estimates in Lean](../lean/Arithmetic/Foundations/Completion/Gap22.lean)

**Equations for rigidity.** Over an infinite field let $e$ be the least degree of a nonzero equation vanishing on matrices of order $n$ repairable to rank at most $r$ in $s$ entries. If $r/n$ stays away from zero and one and $D=(n-r)^2-s>0$, then $\log e=\Theta(\log n+n^2/D)$. Polynomial degree is possible exactly for $D=\Omega(n^2/\log n)$.<br>
[66.1](chapters/equations22.tex#L11), p. 636 · [Monomial count in Lean](../lean/Arithmetic/Foundations/Completion/Terms22.lean)

**Rank two.** Over each field, deciding whether a partial matrix admits a completion of rank at most two is polynomial-time equivalent to feasibility of polynomial systems over that field. For integer coefficients the specified entries can all be zero or one. Apart from the pivot and one column per wire, each gate adds at most 147 rows and columns in total, counting the gates used to build constants.<br>
[81.7](chapters/critical23.tex#L549), p. 752 · [All fields in Lean](../lean/Arithmetic/Foundations/Codes/RankTwoBinary.lean#L254) · [Binary field](../lean/Arithmetic/Foundations/Codes/RankTwoCompletion.lean#L178) · [Reverse construction](../lean/Arithmetic/Foundations/Codes/RankTwoCircuits.lean#L538)

## Reconstruction and representations

**Three subspaces.** For three pairs $L_i\subseteq U_i$ with finite coordinate cost, the excess over ambient dimension is the least defect dimension of an intermediate triple $L_i\subseteq Y_i\subseteq U_i$. The defect measures relations modulo pairwise relations. For three readers this same defect gives the storage overhead at the individual probe budgets.<br>
[1.3](chapters/triples19.tex#L270), p. 11 · [3.3](chapters/coordinate20.tex#L191), p. 24 · [3.4](chapters/coordinate20.tex#L220), p. 24 · [Coordinate formula in Lean](../lean/Arithmetic/Arrangements/Triples/TripleCost.lean#L73) · [Cut formula](../lean/Arithmetic/Arrangements/Triples/TripleCut.lean#L133) · [Storage argument](chapters/triples19.tex)

**Simultaneous Smith invariants.** One can encode a system of integer polynomial equations, even in noncommuting variables, by prescribing the Smith lists of every consecutive product in a chain of square matrices over $k[[u]]$. Multiplying the exponents by $N$ and the multiplicities by $h$ gives realizability exactly for systems solvable in $\operatorname{Mat}_h(k[u]/(u^N))$.<br>
[30.19](chapters/series-15.tex#L807), p. 287 · Written proof

**Interleaving spaces.** Every finite increasing chain of closed subschemes of affine space over the integers occurs at rational shifts of one pair of integral bifiltrations. Over a nonzero commutative ring $R$ the interleaving sets are $X_i(R)\times R^\times$, with the given inclusions as the shift increases.<br>
[25.1](chapters/interleavings21.tex#L28), p. 199 · [Block calculations in Lean](../lean/Arithmetic/Foundations/Comparisons/Interleavings21.lean)

**Rank tests and degeneration.** Two fixed binary matrix triples satisfy every rectangular pencil rank inequality over every field. Yet no positive number of copies of the first degenerates to the same number of copies of the second, even after adding an arbitrary common summand.<br>
[114.1](chapters/witnesses/quiver.tex#L26), p. 959 · [Geometric statement in Lean](../lean/Arithmetic/Arrangements/Orbits/OrbitGeometry.lean#L191) · [Exact sequences](../lean/Arithmetic/Arrangements/ExactSequences/VirtualTheorem.lean#L29)

**Four labels and five.** For two complementary lists of four $n$-dimensional subspaces, tests of label dimension at most $n$ suffice to compare all tensor-sum dimensions. This is sharp over $\mathbb F_3$ for $n\ge2$. With five labels the problem is complete among co-recursively enumerable problems over each field, even for binary slopes.<br>
[116.6](chapters/witnesses/stars.tex#L63), p. 969 · [116.7](chapters/witnesses/stars.tex#L121), p. 970 · [Four labels in Lean](../lean/Arithmetic/Rank/Pairs/RankFourOrder.lean#L39) · [Sharpness](../lean/Arithmetic/Rank/Pairs/RankFourSharp.lean#L76) · [Five labels](../lean/Arithmetic/Rank/Pairs/RankTwistRawComplete.lean#L20)

## Arrays of bases

**Rota’s basis conjecture under girth hypotheses.** Given $n$ bases of rank $n$, the rows can be rearranged into $n$ column bases if every set of at most $n-d$ labelled occurrences is independent and $64d\le n$. For vectors over a division ring, $24d\le n$ suffices. With arbitrary repetitions and independence tested only on distinct points, a separate theorem gives $K^{100}d\le n$ as a sufficient condition, where $K=2(10^{150})^{301}$.<br>
[121.1](chapters/witnesses/rota-constants.tex#L8), p. 986 · [121.2](chapters/witnesses/rota-constants.tex#L15), p. 986 · [Labelled occurrences in Lean](../lean/Arithmetic/Bases/Reserves/RiverArbitrary.lean#L37) · [Vector bases](../lean/Arithmetic/Bases/Reserves/RiverLinear.lean#L59) · [Repeated points](../lean/Arithmetic/Bases/RepeatedPoints/RotaFull.lean#L13)
