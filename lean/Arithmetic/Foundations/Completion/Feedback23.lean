import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Static feedback at the critical dimension

The original question is whether the stabilizable triples are dense. We state
the full even-dimensional answer and prove its first case, including openness
in the space of arbitrary triples and gains of unbounded norm. Separately we
check the degree and dimension arithmetic used for all sizes in paper SF.
-/

namespace Feedback23
open Matrix Polynomial

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev System (n m p : ℕ) := Mat n n × Mat n p × Mat m n

/-- All complex zeros of the characteristic polynomial are in the open
left half-plane. -/
def Hurwitz {n : ℕ} (M : Mat n n) : Prop :=
  ∀ z : ℂ, (M.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → z.re < 0

def Stabilizable {n m p : ℕ} (S : System n m p) : Prop :=
  ∃ K : Mat p m, Hurwitz (S.1 + S.2.1 * K * S.2.2)

/-- Eremenko and Gabrielov, p. 306, phrased as the negative answer.
Here m counts outputs and p counts inputs. -/
def EvenFeedbackObstruction : Prop :=
  ∀ m p : ℕ, 0 < m → 0 < p → Even m → Even p →
    ¬Dense {S : System (m*p) m p | Stabilizable S}

private lemma root_product (r : Multiset ℂ) (t : ℝ) (lo : -1 ≤ t) (hi : t ≤ 1)
    (left : ∀ z ∈ r, z.re < 0) :
    ‖(r.map fun z => (t : ℂ) - z).prod‖ ≤ ‖(r.map fun z => (1 : ℂ) - z).prod‖ := by
  induction r using Multiset.induction_on with
  | empty => simp
  | @cons z r ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
    refine mul_le_mul ?_ (ih fun a ha => left a (Multiset.mem_cons_of_mem ha))
      (norm_nonneg _) (norm_nonneg _)
    have hz := left z (Multiset.mem_cons_self z r)
    have h : ‖(t : ℂ) - z‖ ^ 2 ≤ ‖(1 : ℂ) - z‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤ 1 + t - 2*z.re by linarith)]
    nlinarith [norm_nonneg ((1 : ℂ) - z)]

/-- A necessary test for stability at every real point of the unit interval. -/
theorem interval_test {n : ℕ} (M : Mat n n) (stable : Hurwitz M) (t : ℝ)
    (lo : -1 ≤ t) (hi : t ≤ 1) :
    |(scalar _ t - M).det| ≤ |(scalar _ 1 - M).det| := by
  let P := M.charpoly.map (algebraMap ℝ ℂ)
  have mono : P.Monic := M.charpoly_monic.map _
  have left : ∀ z ∈ P.roots, z.re < 0 :=
    fun z hz => stable z ((mem_roots mono.ne_zero).mp hz)
  have h := root_product P.roots t lo hi left
  have ev (s : ℝ) :
      ‖(P.roots.map fun z => (s : ℂ) - z).prod‖ = |(scalar _ s - M).det| := by
    rw [← eval_eq_prod_roots_sub_of_monic_of_splits_id mono (IsAlgClosed.splits P)]
    change ‖(M.charpoly.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ s)‖ = _
    rw [eval_map, eval₂_at_apply, Matrix.eval_charpoly]
    exact Complex.norm_real _ |>.trans (Real.norm_eq_abs _)
  rw [← ev t, ← ev 1, Complex.ofReal_one]
  exact h

section TwoChannels

abbrev Triple := System 4 2 2
abbrev MinorVector := Fin 6 → ℝ

/-- The six maximal minors of the graph, up to a fixed signed permutation. -/
def graph (K : Mat 2 2) : MinorVector :=
  ![1, K 0 0, K 0 1, K 1 0, K 1 1, K.det]

def Plucker (y : MinorVector) : Prop :=
  y 0 * y 5 = y 1 * y 4 - y 2 * y 3

def weight (S : Triple) (s : ℝ) : ℝ := (scalar _ s - S.1).det

def numerator (S : Triple) (s : ℝ) : Mat 2 2 :=
  S.2.2 * (scalar _ s - S.1).adjugate * S.2.1

def pairing (d : ℝ) (N : Mat 2 2) (y : MinorVector) : ℝ :=
  d^2 * y 0 - d * (N 0 0*y 1 + N 1 0*y 2 + N 0 1*y 3 + N 1 1*y 4) + N.det*y 5

def value (S : Triple) (s : ℝ) (y : MinorVector) : ℝ :=
  pairing (weight S s) (numerator S s) y

lemma pairing_graph (d : ℝ) (hd : d ≠ 0) (N K : Mat 2 2) :
    pairing d N (graph K) = d * (d * (1 - K * (d⁻¹ • N)).det) := by
  simp [pairing, graph, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- A polynomial test in all entries of the triple, also when the gain
approaches infinity along a sequence. -/
lemma value_graph (S : Triple) (K : Mat 2 2) (s : ℝ) (h : weight S s ≠ 0) :
    value S s (graph K) =
      weight S s * (scalar _ s - (S.1 + S.2.1 * K * S.2.2)).det := by
  let M := scalar _ s - S.1
  have hm : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)
  have fac : scalar _ s - (S.1 + S.2.1 * K * S.2.2) =
      M * (1 - (M⁻¹ * S.2.1) * (K * S.2.2)) := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc M, ← Matrix.mul_assoc M M⁻¹,
      hm, Matrix.one_mul, ← Matrix.mul_assoc, ← sub_sub]
  have hn : S.2.2 * M⁻¹ * S.2.1 = (weight S s)⁻¹ • numerator S s := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  rw [fac, Matrix.det_mul, Matrix.det_one_sub_mul_comm, Matrix.mul_assoc K,
    ← Matrix.mul_assoc S.2.2, hn]
  exact pairing_graph _ h _ _

/-- Conditions on a norm-one graph or a limit of such graphs.
The zero-weight alternatives keep the tests closed at singular samples. -/
def Passes (S : Triple) (y : MinorVector) : Prop :=
  Plucker y ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1,
    weight S 1 = 0 ∨ weight S t = 0 ∨
      |weight S 1 * value S t y| ≤ |weight S t * value S 1 y|

lemma stable_passes (S : Triple) (stable : Stabilizable S) :
    ∃ y : Metric.sphere (0 : MinorVector) 1, Passes S y := by
  obtain ⟨K, h⟩ := stable
  have nz : graph K ≠ 0 := fun e => by
    have he := congrFun e 0
    simp [graph] at he
  let c := ‖graph K‖⁻¹
  have hc : c • graph K ∈ Metric.sphere (0 : MinorVector) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul]
    simp [c, nz]
  refine ⟨⟨_, hc⟩, ?_, ?_⟩
  · change Plucker (c • graph K)
    simp [Plucker, graph, Matrix.det_fin_two]
    ring
  · intro t ht
    by_cases h1 : weight S 1 = 0
    · exact Or.inl h1
    by_cases ht0 : weight S t = 0
    · exact Or.inr (Or.inl ht0)
    refine Or.inr (Or.inr ?_)
    have map (s : ℝ) : value S s (c • graph K) = c * value S s (graph K) := by
      simp only [value, pairing, Pi.smul_apply, smul_eq_mul]
      ring
    change |weight S 1 * value S t (c • graph K)| ≤ |weight S t * value S 1 (c • graph K)|
    rw [map, map, value_graph _ _ _ h1, value_graph _ _ _ ht0]
    have e := mul_le_mul_of_nonneg_left (interval_test _ h t ht.1 ht.2)
      (abs_nonneg (weight S 1 * c * weight S t))
    simp only [abs_mul] at e ⊢
    convert e using 1 <;> ring

abbrev Direction := Metric.sphere (0 : MinorVector) 1

theorem closed_tests : IsClosed {S : Triple | ∃ y : Direction, Passes S y} := by
  letI : CompactSpace Direction := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have proj : {S : Triple | ∃ y : Direction, Passes S y} =
      Prod.fst '' {x : Triple × Direction | Passes x.1 x.2} := by
    ext S
    simp
  rw [proj]
  apply isClosedMap_fst_of_compactSpace
  simp only [Passes, Set.setOf_and, Set.setOf_forall, Set.setOf_or]
  have coord (i : Fin 6) : Continuous (fun x : Triple × Direction => x.2.1 i) :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have wt (s : ℝ) : Continuous (fun x : Triple × Direction => weight x.1 s) :=
    (continuous_const.sub continuous_fst.fst).matrix_det
  have val (s : ℝ) : Continuous (fun x : Triple × Direction => value x.1 s x.2) := by
    have num : Continuous (fun x : Triple × Direction => numerator x.1 s) :=
      (continuous_fst.snd.snd.matrix_mul
        (continuous_const.sub continuous_fst.fst).matrix_adjugate).matrix_mul continuous_fst.snd.fst
    exact ((((wt s).pow 2).mul (coord 0)).sub ((wt s).mul
      (((((num.matrix_elem 0 0).mul (coord 1)).add ((num.matrix_elem 1 0).mul (coord 2))).add
        ((num.matrix_elem 0 1).mul (coord 3))).add ((num.matrix_elem 1 1).mul (coord 4))))).add
      (num.matrix_det.mul (coord 5))
  apply IsClosed.inter
  · unfold Plucker
    exact isClosed_eq ((coord 0).mul (coord 5))
      (((coord 1).mul (coord 4)).sub ((coord 2).mul (coord 3)))
  · apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    apply IsClosed.union
    · exact isClosed_eq (by unfold weight; fun_prop) continuous_const
    apply IsClosed.union
    · exact isClosed_eq (by unfold weight; fun_prop) continuous_const
    exact isClosed_le ((wt 1).mul (val t)).abs ((wt t).mul (val 1)).abs

/-- A companion system with complex denominator s²-s+1+is and numerator
s-2-is. The signs use positive feedback A+BKC. -/
def witness : Triple :=
  ( !![1,1,1,0; -1,1,0,1; -1,0,0,0; 0,-1,0,0],
    !![1,1; -1,1; -2,0; 0,-2],
    !![1,0,0,0; 0,1,0,0] )

def denominator (s : ℝ) := (s^2 - s + 1)^2 + s^2

lemma real_pencil (s : ℝ) : scalar _ s - witness.1 =
    !![s-1,-1,-1,0; 1,s-1,0,-1; 1,0,s,0; 0,1,0,s] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [witness, Matrix.scalar_apply, Matrix.diagonal_apply]

set_option maxHeartbeats 600000 in
lemma weight_witness (s : ℝ) : weight witness s = denominator s := by
  rw [weight, real_pencil, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  change (-1:ℝ)^0 * (s-1) * (!![s-1,0,-1; 0,s,0; 1,0,s] : Mat 3 3).det +
    (-1:ℝ)^1 * (-1) * (!![1,0,-1; 1,s,0; 0,0,s] : Mat 3 3).det +
    (-1:ℝ)^2 * (-1) * (!![1,s-1,-1; 1,0,0; 0,1,s] : Mat 3 3).det +
    (-1:ℝ)^3 * 0 * (!![1,s-1,0; 1,0,s; 0,1,0] : Mat 3 3).det = _
  simp [Matrix.det_fin_three, denominator]
  ring

def realPart (s : ℝ) := (s^2-s+1)*(s-2)-s^2
def skewPart (s : ℝ) := s*(s^2-1)

set_option maxHeartbeats 800000 in
lemma numerator_witness (s : ℝ) : numerator witness s =
    !![realPart s, skewPart s; -skewPart s, realPart s] := by
  let M := scalar _ s - witness.1
  let x := realPart s
  let y := skewPart s
  let u := (s-1)*x + y - denominator s
  let v := (s-1)*y - x - denominator s
  let H : Mat 4 2 := !![x,y; -y,x; u,v; -v,u]
  have prod : M * H = denominator s • witness.2.1 := by
    dsimp only [M]
    rw [real_pencil]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, u, v, x, y, realPart, skewPart, denominator, witness,
        Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  have eq : denominator s • (M.adjugate * witness.2.1) = denominator s • H := by
    rw [← Matrix.mul_smul, ← prod, ← Matrix.mul_assoc, Matrix.adjugate_mul,
      Matrix.smul_mul, Matrix.one_mul]
    change weight witness s • H = _
    rw [weight_witness]
  have nz : denominator s ≠ 0 := by
    unfold denominator
    by_cases h : s = 0
    · norm_num [h]
    positivity
  have eq' := smul_right_injective (Mat 4 2) nz eq
  change witness.2.2 * M.adjugate * witness.2.1 = _
  rw [Matrix.mul_assoc, eq']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [witness, H, x, y, Matrix.mul_apply, Fin.sum_univ_four]

def sample (s : ℝ) (y : MinorVector) : ℝ :=
  denominator s * y 0 - realPart s * (y 1 + y 4) +
    skewPart s * (y 2 - y 3) + ((s-2)^2+s^2) * y 5

lemma value_witness (s : ℝ) (y : MinorVector) :
    value witness s y = denominator s * sample s y := by
  rw [value, weight_witness, numerator_witness]
  simp [pairing, sample, denominator, realPart, skewPart, Matrix.det_fin_two]
  ring

/-- The samples at 1 and -1 are proportional, with factor 5.
The interval test forces both, hence all samples, to vanish. -/
lemma no_direction (y : Direction) : ¬ Passes witness y := by
  rintro ⟨rel, h⟩
  have pos (s : ℝ) : 0 < denominator s := by
    unfold denominator
    by_cases e : s = 0
    · norm_num [e]
    positivity
  have le (s : ℝ) (lo : -1 ≤ s) (hi : s ≤ 1) :
      |sample s y| ≤ |sample 1 y| := by
    have nh (s : ℝ) : weight witness s ≠ 0 := by rw [weight_witness]; exact (pos _).ne'
    have test := ((h s ⟨lo, hi⟩).resolve_left (nh 1)).resolve_left (nh s)
    rw [weight_witness, weight_witness, value_witness, value_witness,
      ← mul_assoc, ← mul_assoc, mul_comm (denominator s) (denominator 1),
      abs_mul _ (sample s y), abs_mul _ (sample 1 y)] at test
    exact le_of_mul_le_mul_left test (abs_pos.mpr (mul_pos (pos _) (pos _)).ne')
  have ratio : sample (-1) y = 5 * sample 1 y := by
    unfold sample denominator realPart skewPart
    ring
  have zero : sample 1 y = 0 := by
    have h1 := le (-1) le_rfl (by norm_num)
    rw [ratio, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 5)] at h1
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have vanishes (s : ℝ) (lo : -1 ≤ s) (hi : s ≤ 1) : sample s y = 0 := by
    have hh := le s lo hi
    rw [zero, abs_zero] at hh
    exact abs_nonpos_iff.mp hh
  have h0 := vanishes 0 (by norm_num) (by norm_num)
  have hp := vanishes (1/2) (by norm_num) (by norm_num)
  have hm := vanishes (-1/2) (by norm_num) (by norm_num)
  unfold sample denominator realPart skewPart at zero h0 hp hm
  have a : y.1 0 = 0 := by linarith
  have b : y.1 5 = 0 := by linarith
  have c : y.1 1 = -y.1 4 := by linarith
  have d : y.1 2 = y.1 3 := by linarith
  unfold Plucker at rel
  rw [a, c, d] at rel
  have e : y.1 4 = 0 := by nlinarith [sq_nonneg (y.1 3)]
  have f : y.1 3 = 0 := by nlinarith [sq_nonneg (y.1 4)]
  have z : y.1 = 0 := by
    funext i
    fin_cases i <;> simp [a, b, c, d, e, f]
  have unit := y.2
  rw [Metric.mem_sphere, z, dist_self] at unit
  exact zero_ne_one unit

theorem two_channels : ¬Dense {S : System 4 2 2 | Stabilizable S} := by
  intro dense
  have inside : witness ∈ {S : Triple | ∃ y : Direction, Passes S y} :=
    (closure_minimal (fun S h => stable_passes S h) closed_tests) (dense witness)
  obtain ⟨y, h⟩ := inside
  exact no_direction y h

end TwoChannels

section DegreeCount

/-- Extra coefficients allowed in lower triangular changes of a reduced
basis with ordered row degrees. -/
def extra {k : ℕ} (δ : Fin k → ℤ) : ℤ :=
  ∑ i, ∑ l, max 0 (δ i - δ l - 1)

theorem basis_parameters {k : ℕ} (δ : Fin k → ℤ) :
    (∑ i, ∑ l, max 0 (δ i - δ l + 1)) = (k:ℤ)^2 + extra δ := by
  have split (i l : Fin k) : max 0 (δ i - δ l + 1) =
      (δ i - δ l + 1) + max 0 (δ l - δ i - 1) := by omega
  simp_rw [split, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, extra]
  rw [Finset.sum_comm (f := fun i l => max 0 (δ l - δ i - 1))]
  ring

/-- The exceptional degree list pays for the cheaper singular determinant
on each of the real and imaginary copies of the rows. -/
theorem one_column_pays {k : ℕ} (δ : Fin k → ℤ) (j : Fin k) :
    ∑ i, max 0 (δ i - δ j - 1) ≤ extra δ := by
  refine Finset.sum_le_sum ?_
  intro i _
  exact Finset.single_le_sum (f := fun l => max 0 (δ i - δ l - 1))
    (fun l _ => le_max_left _ _) (Finset.mem_univ j)

theorem singular_budget {k : ℕ} (δ : Fin k → ℤ) (j : Fin k)
    (total t : ℤ) (ht : 0 ≤ t) :
    total + 1 ≤
    2 * ((k:ℤ) * t + extra δ) + (total - 2*t) + 1 -
      2 * (∑ i, max 0 (δ i - δ j - 1)) := by
  have hk : 1 ≤ (k:ℤ) := by exact_mod_cast (show 1 ≤ k from Nat.succ_le_of_lt (Fin.pos j))
  nlinarith [one_column_pays δ j]

end DegreeCount
end Feedback23
