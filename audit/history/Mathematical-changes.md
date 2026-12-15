# What changed in the arguments

> This report covers the 14 December edition, Chapters 1–104. See [the integration notes](../Integration.md) for the present edition.

The edition starts with a table of four binary words. Two facts drive the first chapters. At the exact reading budget, each answer fixes a path. The paths for a prescribed tuple can be put together if each pair can. Passing to the relation of compatible pairs, then, changes the possible answers without changing the readers. The fixed relations on bits are precisely those closed under majority. This is also the local extension argument in Chapter 89. A separate argument with the paths on the zero input survives in the Lean development.

There is more structure when the answers are linear restrictions. Duality identifies the extra answers with the dual of the space of relations modulo pairwise relations. For three subspaces its dimension is the usual defect of distributivity. The same defect appears in the three-interval minimum. Here one must check the induced map of defect spaces before identifying the costs of storage and coordinate factorization. The three binary answers in the introduction already separate the questions if that map is nonzero.

There is a direct connection to the invariance argument. In Lemma A the excess of the join and meet over the two original values is exactly a sum of dimensions of these same relation quotients. All terms have the right sign. At equality every positive-weight triple is distributive, though its adapted basis can depend on the triple. The Lean proof [relationEquiv](../../lean/Arithmetic/Foundations/Lattices/Maximizers.lean) identifies the two quotients over an arbitrary ring. The passage from vanishing to an adapted basis is part of the paper proof.

Section 7.1.1 keeps the difference of two slope parameters in this formula. The resulting extra term is the parameter difference times the length of the quotient of the first minimizer by the intersection. This proves nesting at distinct parameters and gives the equality condition at a tie. No splitting assumption on the finite length object enters the calculation.

Two other comparisons are worth reading together.

* The extremal argument about a character orbit and the one about Frobenius conjugates are both Lemma A on page 2. What remains of each proof is the description of its invariant spaces. Characters give a grading. Frobenius gives descent. See Chapters 75 and 77.
* The projection estimate for a generic point and the calculation with prescribed polynomial tests count the same independent coordinates. Allowing the tests themselves to vary after seeing the point changes the target. Chapters 65 and 69 isolate that change of quantifiers.

The [chapter table](Chapter-origins.csv) records where the preceding papers went. The three reviews below were made by subject, before the final adjustments to cross-references. A and B refer to attachments 1 and 2. Counts in a review are local and the reviews overlap.

## Coordinates, subspaces, storage and comparisons

The review covers 21 chapter roots and their mathematical inputs. Counting explicit source labels before merging the article wrappers gave 355 distinct names in the first archive, 359 in the second and 398 after editing. Every result label is represented. The repeated names account, twist and escape were disambiguated by a suffix 19 in the first chapter. The two statements of the three-reader result now share one proposition, with labels storage19 and three18. The Jordan example is defined once beside the spectrum theorem. The comparison of a common coefficient rule with unrestricted storage now follows the entropy formula, retaining the label shared20. These are checks on retention. They do not certify all the proofs.

### Arguments in common

* The obstruction D of a triple is first homology for the complex with the ambient space in degree zero. Its length is the error in inclusion-exclusion. The equality test after inc19 uses a linear extension of the poset of nonempty label sets to pass from a dimension count to distributivity, including over nonsplit modules. It also supplies the complements used in storage and tensor products.
* At a tight probe budget each answer fixes a path. Pairwise agreement of the paths on shared cells suffices for amalgamation, so the same trees work for the relation completed by its pairs. This proves the lower bound for individually and pairwise surjective observations directly, without joint independence. For binary observations the equality case of the completion operation is closure under majority. The conditional entropy proof for three readers, the probability-vector proof of the overlap bound and the proof by conditional laws are retained.
* In the three-pair interval problem the single-subspace minimum for the pencil rank is the sum of the kernel length, cokernel length and the dimension of the enlarged lower span modulo the restricted upper intersection. The constructions of cf:interval work in both directions before minimizing. The original dimension check remains. H at parameter three for the six spaces gives a minimizing subspace. H at parameter two for projection kernels gives the nearest split subspace in the interference problem.
* The rank at precision j in the pencil is the diagonal of the two-precision cut-state count. Complementary label sets identify the homology used for storage with the cohomology used for tensor prices after a sign change and reindexing. The common intersection and common quotient have different roles at the two ends.
* The weighted repair curve gives exterior multiplicities by its slope jumps. Tensoring multiplies the corresponding truncated polynomial. The opening to Part II illustrates why two lists of unit price one behave differently on squaring. The graded example over groups keeps the extension price distinct from the graded lower bound.
* The simultaneous-basis results use the same retraction as the full realization. The two-register criterion and its complexity results are cited from their proofs. The comparison of reusable derivations, Smith weights and definability now leads to the corresponding chapters.

### Distinct proofs kept

The direct induction by extending forms is given for a product of possibly different tensor factors alongside the homological argument. The sharp power coefficient has both a pairwise-completion argument and the earlier ordered-reader calculation. The short transcript count in logarithmic codimension is included alongside the uniform two-round lower bound. The variational argument for strictness in the flag criterion is retained, as is the conditional probability calculation for a random span inside the largest tight space. The real-exponent continuation for column scaling is shared with the following chapter.

## Review of the elementary divisors series and related chapters

The comparison uses the long edition of the series, all twenty lettered sections, the sections on simultaneous lifts, distributivity and octic fields, and the five chapters on finite determination, local realizations, minimum indices, cubes and Fourier duality. The alternate short articles share their main inputs with the series. The triangle diagram from the joint-observations wrapper now appears with the underlying example. The counting version of the marked-vertex test now accompanies the feasibility argument.

### Retention

The structural audit matched every explicit label in these sections of the two source editions to a generated chapter, allowing namespaced labels. There were 915 labels in A and 918 in B. The additional three labels are free24, rangecost and fbranches. There are 191 theorems, 66 propositions, 62 corollaries, 60 lemmas, nine numbered examples and 357 proof environments in the generated sections, matching the larger set of statements in B. Both figure references created by the illustration macro resolve in the assembled auxiliary file. Neither label checks nor matching counts constitute a verification of the proofs.

### Shared arguments

- The column space of the multiplication pairing gives the minimum witness dimension and the minimum rank of a joint completion in one proposition. The commuting case still identifies a quotient with nondegenerate pairing.
- The same alternating-sum calculation gives the equality cases for missing patterns and for the sharp interpolation threshold on the Boolean cube. Its characteristic-two exceptions are retained, as is the separate interpolation proof.
- An adapted basis of the primitive subspace gives a filtered digit basis. This covers the single-jump calculation and the primitive flags in the function-field construction. The independent coproduct proof remains in the latter. Induction on a single height-one Hopf subalgebra and the tangent-derivation proof both give Smith factorization.
- The convolution theorem for flags supplies the common defect in the Fourier-duality chapter. The finite-precision diagram test uses the storage and repair theorems for three submodules and then the count of injective maps by subtraction over kernels. Equal precision cutoffs for Breuil modules and subgroup equations refer to different categories.
- The high-ramification estimate, the exact carry test, the independent random-matrix argument for binary full rank, and the separate matching construction with the weaker rate are all present. The five-graph proof now credits the other ten-label calculation.
- Cross-references from the old guide to restricted data are incorporated near the relevant statements. The four part openings compare bases for equal Smith polynomials, ranks of branch tests, coordinate observation orders and distinct local obstructions.

This review covers the indicated mathematical chapters.

## Matrix completion, rigidity and polynomial tests

The first archive supplies the chapters on connectivity, deletion, tensors and the three-core. The second has additional projection and interpolation arguments. Both are needed. We compared 28 chapter roots and their inputs before merging the chapter headings and bibliography. Counting distinct source labels before the author credits gave 506 and 477 in the two revisions and 545 after editing. All the labels in either source are still represented, including those on statements that were joined. These counts help detect omissions. They do not certify the proofs.

### Results now proved together

* The algebraic content of deletion is stated once for polynomial parametrisations in characteristic zero (`gh:field`). It applies on the closure of the image. This lets the tensor chapter use the same argument for competitors of bounded border rank. Its lattice condition remains essential. The sign change on a single colour class in the part opening shows why the differential test alone can fail.
* The dimension of a fixed constructible target gives the exact number of coordinates that a general point must change to reach it (`gap:coordinatecost`). The same projection argument treats both a coordinate space of matrices and the zero set of fixed tests. Choosing coefficients after seeing the matrix changes the question. The two-rowed example in characteristic two now introduces this distinction once.
* Bier’s integral basis is proved at the first use (`ct:bierbasis`). The two applications are dual. One prescribes a functional on monomials in order to fit minor coefficients, the other evaluates the monomials to interpolate on weight classes.
* The three dense graph statements share one theorem (`st:exactmore`, `st:exact`, `st:globalexact`). The two counts of missing edges differ by one. The shorter estimate at small complementary dimension and the argument for every fixed positive density are both retained.
* The first-order coefficient identity (`cr:pair`) reappears in the Hamiltonian cycle coefficient and in the ideal proof with one surviving placeholder. The quadratic and cycle constructions are cross-referenced where reused. The exact-power argument and elimination argument for radicals remain distinct.

### Comparisons worth preserving

* Completing a diagonal, choosing a projective line in each coordinate plane and changing entries on a matching are related by inversion. The projective argument and the Schur complement limiting argument are both present. On a matching of nine positions the same 42 solutions occur in every order at least nine. The construction of open sets with an even number of real answers carries over. The cyclic obstruction and its full distance formula, the planar octagon and the construction for general cycle length are retained.
* Both estimates for the determinant pencil remain, including the greedy proof with constant eight and the weighted matroid proof with constant four. The character-table argument includes the direct calculation with a signed representative and the indicator method. The tour chapter includes both the binomial tail argument and the balanced character construction. The plane chapter includes the finite-coefficient obstruction as well as the exact pair count.
* Polynomial circuit separations, fixed-width counting algorithms and numerical exponents relying on recent external manuscripts are identified as external inputs. The reductions and bounds in terms of the matrix multiplication exponent stand independently of those claims. No independent verification of those external manuscripts is implied.

## Alternate arguments in the earlier edition

The two sets of sources occasionally give quite different proofs under the same label. Some short variants now follow a longer proof as unnumbered text. Here are useful places to check against [Origins.csv](Origins.csv).

| Chapter | Distinction retained |
|---|---|
| 26 | The augmentation filtration and a calculation with primitive monomials give the multiplicity formula without derivations. |
| 31 | Eventual periodicity of powers of the truncated map over a finite field gives a second necessity proof. The stable image argument also works over infinite perfect fields. |
| 36 | The partition bound uses only a weight sum obtained by orthogonality. Fixing the first two weights gives the sharper estimate. |
| 38 | A lattice determinant and complementary minors prove the precision formula and duality for free codes. |
| 74 | A separate zero test over finite fields permits a second low-rank approximation. |
| 89 | The random binary construction and the explicit Vandermonde construction have different estimates. |
| 91 | Taking fewer than $r-1$ columns sacrifices part of the estimate in return for a probability tending to one. A moving window proof of incomparability uses fresh diagonal entries. |
| 100 | The direct induction below rank $2^d$ uses orthogonal coordinate slices. It gives a shorter route in that range. |

The chapters use the full hypotheses of these arguments. The ledger locates statements and proofs. A common label or a strong text match alone cannot establish mathematical equivalence.
