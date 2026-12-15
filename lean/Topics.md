# Proofs by subject

For statement numbers and page references see the [result index](Proof-index.md).

The links below lead directly to Lean files. Read each theorem with its
hypotheses and the definitions imported by the file. The archive includes
special cases, reductions and conditional statements. The unrestricted
square-array form of Rota's basis conjecture remains open.

## Matroids and array completions

| Module | Content |
| --- | --- |
| [RotaDense](Arithmetic/Bases/Types/RotaDense.lean) | Dense repeated basis types, with the threshold defined in [RotaDenseDef](Arithmetic/Bases/Types/RotaDenseDef.lean) |
| [RotaDenseSort](Arithmetic/Bases/Types/RotaDenseSort.lean) | The deterministic separating-mask inequality for rank |
| [RotaRepeated](Arithmetic/Bases/Types/RotaRepeated.lean) | Four repeated types in ranks divisible by four under multiplicity bounds |
| [RotaSageRota](Arithmetic/Bases/Types/RotaSageRota.lean) | A sufficient incidence certificate for arrangements with repeated types |
| [RotaSumMatroid](Arithmetic/Bases/Exceptional/RotaSumMatroid.lean) | Three exceptional rows and repeated bases |
| [RotaVectorLast](Arithmetic/Bases/FinalRow/RotaVectorLast.lean) | Three exceptional vector rows with a universal final row |
| [RotaBinFive](Arithmetic/Bases/Binary/RotaBinFive.lean) and [RotaGPFive](Arithmetic/Bases/FinalRow/RotaGPFive.lean) | Rank-five prefixes in the binary case and under general-position hypotheses |
| [DeltaLayerCommon](Arithmetic/Bases/Layers/DeltaLayerCommon.lean) and [DeltaLayerFlag](Arithmetic/Bases/Layers/DeltaLayerFlag.lean) | Common independent sets and layered bases |
| [DeltaPaveSparse](Arithmetic/Bases/Paving/DeltaPaveSparse.lean) and [DeltaPaveUniform](Arithmetic/Bases/Paving/DeltaPaveUniform.lean) | Paving matroids with additional hypotheses |
| [RotaEnergy](Arithmetic/Bases/Packing/RotaEnergy.lean) | Rank and width bounds for a designated partial packing |
| [RotaFull](Arithmetic/Bases/RepeatedPoints/RotaFull.lean) | High-girth theorem allowing repeated points across the input bases |
| [RiverArbitrary](Arithmetic/Bases/Reserves/RiverArbitrary.lean) and [RiverLinear](Arithmetic/Bases/Reserves/RiverLinear.lean) | Girth bounds for labelled bases of matroids and vector spaces |
| [RiverPairPrice](Arithmetic/Bases/Reserves/RiverPairPrice.lean), [RiverStarMatch](Arithmetic/Bases/Reserves/RiverStarMatch.lean) and [RiverFractionReserve](Arithmetic/Bases/Reserves/RiverFractionReserve.lean) | Auxiliary matching, fractional and reserve arguments |
| [`ValuedProduct.guarantee_iff`](Arithmetic/Bases/FinalRow/ValuedProduct.lean#L68), [`ValuedProduct.last_basis`](Arithmetic/Bases/FinalRow/ValuedProduct.lean#L81) | The optimal determinant guarantee for a fixed placement of the first rows |

## Ranks, graphs and representations

| Module | Content |
| --- | --- |
| [`Tri94.universal`](Arithmetic/Rank/Ternary/Tri94.lean#L72) | One graph with minimum rank $3N+1$ at every size and over every field |
| [`NormalGap.trivial_word`](Arithmetic/Rank/Decidability/NormalGap.lean#L111), [`NormalGap.perm_rank`](Arithmetic/Rank/Decidability/NormalGap.lean#L140), [`NormalGap.value_eight`](Arithmetic/Rank/Decidability/NormalGap.lean#L166) | Normal closure of the relators, permutation rank and the limit at eight |
| [`HoleMatrix.scalar_profile`](Arithmetic/Rank/Profiles/HoleMatrix.lean#L88), [`SixDirections.profile`](Arithmetic/Arrangements/Coordinates/SixDirections.lean#L695) | Independent entries and five marked directions per entry |
| [`SquareCorrection.corrected_blocks`](Arithmetic/Rank/Orthogonal/SquareCorrection.lean#L79), [`Signed416.test_projections`](Arithmetic/Rank/Orthogonal/Signed416.lean#L624) | Correction of approximate squares and the signed test projections |
| [`FrameConstants.wire`](Arithmetic/Rank/Orientation/FrameConstants.lean#L78), [`MinimalCharge.minimal_profile`](Arithmetic/Rank/Circuits/MinimalCharge.lean#L69) | Four diagonal errors and the common kernel in a minimal factor space |
| [`Movement.four_copies`](Arithmetic/Rank/Decidability/Movement.lean#L140), [`FixedThreshold.uniform`](Arithmetic/Rank/Decidability/FixedThreshold.lean#L128), [`RationalThreshold.uniform_all`](Arithmetic/Rank/Decidability/RationalThreshold.lean#L377) | Moving points, fixed integer values and the uniform reduction at every rational value above two |
| [`AttainmentPair.rational_pair_iff`](Arithmetic/Rank/Orthogonal/AttainmentPair.lean#L307) | Divisibility and order for two prescribed profiles. The simultaneous graph construction is in the text. |
| [`OrbitGeneric.polynomial_pre`](Arithmetic/Arrangements/Orbits/OrbitGeneric.lean#L78), [`OrbitGeometry.geometric_separation`](Arithmetic/Arrangements/Orbits/OrbitGeometry.lean#L191) | Generic matrices and orbit closure over the algebraic closure |
| [`PointChord.chord_ideals`](Arithmetic/Arrangements/Curves/PointChord.lean#L90), [`PointIdeal.second_kernel`](Arithmetic/Arrangements/Curves/PointIdeal.lean#L135), [`Denominator.denominator`](Arithmetic/Arrangements/Curves/Denominator.lean#L18) | Point ideals, a kernel on a Weierstrass cubic and divisibility in an integrally closed domain |
| [GraphTriangles](Arithmetic/Rank/Fittings/GraphTriangles.lean) | Triangular and fractional minimal rank of a partial matrix |
| [GraphDump](Arithmetic/Rank/Fittings/GraphDump.lean) and [TriDump](Arithmetic/Rank/Ternary/TriDump.lean) | Reproducible JSON export of the 922-vertex and 94-vertex constructions |
| [RootNumbers](Arithmetic/Rank/Profiles/RootNumbers.lean) and [RootProfiles](Arithmetic/Rank/Profiles/RootProfiles.lean) | Values and fitting-rank profiles |
| [KneserApplications](Arithmetic/Rank/Rational/KneserApplications.lean) and [KneserRaw](Arithmetic/Rank/Rational/KneserRaw.lean) | Rational targets and noncommutative rank constraints |
| [RankAlgebraicOrdered](Arithmetic/Rank/Algebraic/RankAlgebraicOrdered.lean) and [RankClockPolynomial](Arithmetic/Rank/Machines/RankClockPolynomial.lean) | Algebraic tuples and a normalized polynomial objective |
| [RankPrimeFinal](Arithmetic/Rank/Fields/RankPrimeFinal.lean) and [RankIneqSpectrum](Arithmetic/Rank/Fields/RankIneqSpectrum.lean) | Characteristic spectra |
| [RankStrictGrowth](Arithmetic/Rank/Decidability/RankStrictGrowth.lean) and [RankStrictConditional](Arithmetic/Rank/Decidability/RankStrictConditional.lean) | Growth of attaining sizes and consequences conditional on numerical computability |
| [RankLinearFinal](Arithmetic/Rank/Operators/RankLinearFinal.lean) and [RankChannelFinal](Arithmetic/Rank/Operators/RankChannelFinal.lean) | Amplified ratios of linear maps and quantum channels |
| [RankTwistRawComplete](Arithmetic/Rank/Pairs/RankTwistRawComplete.lean) and [RankFourSharp](Arithmetic/Rank/Pairs/RankFourSharp.lean) | Tests of complementary frames with five and four labels |
| [ElmTotal](Arithmetic/Arrangements/Curves/ElmTotal.lean), [ElmMatrix](Arithmetic/Arrangements/Curves/ElmMatrix.lean) and [ElmMordell](Arithmetic/Arrangements/Curves/ElmMordell.lean) | The point-sum criterion for common summands, and matrix and arithmetic forms |

## Additional modules

| Module | Content |
| --- | --- |
| [`TensorSummands.exclude_of_sum`](Arithmetic/Arrangements/Tensors/TensorSummands.lean#L240), [`TensorDescent.Corrections.circuit`](Arithmetic/Arrangements/Tensors/TensorDescent.lean#L98), [`TensorDescent.Corrections.multiplicity`](Arithmetic/Arrangements/Tensors/TensorDescent.lean#L106) | Full-support summands and their multiplicity, assuming the lifting conditions |
| [`TripleCost.triple_identity`](Arithmetic/Arrangements/Triples/TripleCost.lean#L73), [`TripleBlocks.block_identity`](Arithmetic/Arrangements/Triples/TripleBlocks.lean#L79) | Coordinate cost and the subspace minimum for three pairs |
| [`FactorSharp16.least_test_size`](Arithmetic/Foundations/Completion/FactorSharp16.lean#L224), [`FactorStability.near_equality`](Arithmetic/Foundations/Completion/FactorStability.lean#L700) | Sharp factor-analysis cutoff and near equality |
| [`RankTwoBinary.any_field`](Arithmetic/Foundations/Codes/RankTwoBinary.lean#L254), [`RankTwoCircuits.factor_iff`](Arithmetic/Foundations/Codes/RankTwoCircuits.lean#L538) | Arithmetic gates and partial matrices of rank at most two |
| [ArithmeticClosure](Arithmetic/Filtrations/ArithmeticClosure.lean) | Frobenius closure and module formulas |
| [ArithmeticHeight](Arithmetic/Filtrations/ArithmeticHeight.lean) | A determinant estimate under the stated generating and peeling hypotheses |
| [StorageRates](Arithmetic/Readers/StorageRates.lean) and [StorageSizes](Arithmetic/Readers/StorageSizes.lean) | Asymptotic storage rates and finite bounds |
