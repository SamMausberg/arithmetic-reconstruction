import Arithmetic.Bases.RepeatedPoints.RotaFullSchedule
import Arithmetic.Bases.RepeatedPoints.RotaFullGaps
import Arithmetic.Bases.RepeatedPoints.RotaFullRowBounds

/-!
# Placement of buffer and active rows

A single permutation realizes all three families of tests. The buffer groups
retain their prescribed sizes and every active set occupies positions in the
next region. Independent gap sampling supplies the last two fields.
-/

noncomputable section
open scoped Classical
open Set Equiv Rota.Girth
namespace Rota.Full
namespace RowSelection

variable {β ι : Type*} [Fintype β] [Fintype ι] {B : ι → Set β}
    {n d L h k m : ℕ}

abbrev RowTest (β ι : Type*) (L h : ℕ) :=
  (β × Block L h) ⊕ (β × Fin L) ⊕ (ι × Fin L)

lemma row_tests (P : Params n d L h k m) (H : Inputs B n) :
    Fintype.card (RowTest β ι L h) ≤ n^10 := by
  unfold RowTest
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, P.card_block,
    Fintype.card_prod, Fintype.card_prod, H.rows, Fintype.card_fin]
  have hLn := P.Lk.trans P.kn
  have hn := P.nbig
  have hk := P.kn
  have hb := H.cols
  calc
    _ ≤ n^2*n + (n^2*n + n*n) := by gcongr
    _ ≤ 3*n^3 := by
      have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right P.npos (by decide)
      nlinarith only [h₂]
    _ ≤ n*n^3 := Nat.mul_le_mul_right _ (by omega)
    _ = n^4 := by ring
    _ ≤ _ := Nat.pow_le_pow_right P.npos (by decide)

def testSet (buffer : ι → Block L h) (active : Fin L → Set ι) :
    RowTest β ι L h → Set ι :=
  Sum.elim (fun e ↦ {i | buffer i = e.2})
    (Sum.elim (fun e ↦ active e.2) (fun e ↦ active e.2))

def deficiency (B : ι → Set β) (n : ℕ) (i j : ι) : ℝ :=
  ((B i \ B j).ncard:ℝ)/n

def testFn (B : ι → Set β) (n : ℕ) :
    RowTest β ι L h → ι → ℝ :=
  Sum.elim (fun e i ↦ bit (e.1 ∈ B i))
    (Sum.elim (fun e i ↦ bit (e.1 ∈ B i)) (fun e ↦ deficiency B n e.1))

lemma test_range (P : Params n d L h k m) (H : Inputs B n)
    (e : RowTest β ι L h) (i : ι) : 0 ≤ testFn B n e i ∧ testFn B n e i ≤ 1 := by
  rcases e with e|e|e
  · exact ⟨bit_nonneg _,bit_le_one _⟩
  · exact ⟨bit_nonneg _,bit_le_one _⟩
  · change 0 ≤ deficiency B n e.1 i ∧ deficiency B n e.1 i ≤ 1
    unfold deficiency
    refine ⟨by positivity, (div_le_iff₀ P.rnp).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast (ncard_le_ncard (show B e.1 \ B i ⊆ B e.1 from diff_subset)).trans
      (H.sizes _).le

omit [Fintype β] in
lemma sampled_point (B : ι → Set β) (p : β) (S : Set ι) (σ : Perm ι) :
    (∑ i, bit (σ i ∈ S) * bit (p ∈ B i)) =
      ({i | σ i ∈ S ∧ p ∈ B i}.ncard : ℝ) := by
  rw [← sum_bit_set]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : σ i ∈ S <;> simp [hi]

omit [Fintype β] in
lemma all_point (B : ι → Set β) (p : β) :
    (∑ i, bit (p ∈ B i)) = (freq B p : ℝ) :=
  sum_bit_set {i | p ∈ B i}

lemma sum_deficiency (H : Inputs B n) (i : ι) :
    (∑ j, deficiency B n i j) = (loss B (B i) : ℝ) / n := by
  have he (j : ι) : (B i \ B j).ncard = (B j \ B i).ncard := by
    have h₁ := Set.ncard_diff_add_ncard (B i) (B j)
    have h₂ := Set.ncard_diff_add_ncard (B j) (B i)
    rw [union_comm, H.sizes] at h₁
    rw [H.sizes] at h₂
    omega
  simp only [deficiency, he, loss, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]

omit [Fintype β] in
lemma sampled_deficiency (B : ι → Set β) (n : ℕ) (i : ι) (S : Set ι) (σ : Perm ι) :
    (∑ j, bit (σ j ∈ S) * deficiency B n i j) =
      (↑(∑ j ∈ {j | σ j ∈ S}.toFinset, (B i \ B j).ncard) : ℝ)/n := by
  have he : {j | σ j ∈ S}.toFinset = Finset.univ.filter (fun j ↦ σ j ∈ S) := by
    ext j
    simp
  rw [he, Nat.cast_sum, Finset.sum_filter]
  simp only [deficiency, bit, div_eq_mul_inv, Finset.sum_mul, ite_mul, one_mul, zero_mul]

set_option maxHeartbeats 400000 in
lemma groups_of (P : Params n d L h k m) (H : Inputs B n) :
    ∃ size buffer active gap, Groups B n L h k m size buffer active gap := by
  obtain ⟨size,buffer,active,A⟩ := schedule P H.rows
  obtain ⟨gap,hg,hw⟩ := gaps P H
  obtain ⟨σ,hσ⟩ := perm_sample_poly (testSet buffer active) (testFn B n) k n
    (test_range P H) (by have := P.kbig; omega) P.kpow (row_tests P H) H.rows
  have A' := A.perm σ
  refine ⟨size, fun i ↦ buffer (σ i), fun r ↦ {i | σ i ∈ active r}, gap,
    A'.width, A'.card, A'.total, A'.count, A'.disjoint, A'.distinct, ?_, ?_, ?_, hg, hw⟩
  · intro p hp s
    have hx := hσ (Sum.inl (p,s))
    simp only [testSet, testFn, Sum.elim_inl, A.card, sampled_point, all_point] at hx
    exact few_bound P (A.width s).2 hp hx
  · intro p hp r
    have hx := hσ (Sum.inr (Sum.inl (p,r)))
    simp only [testSet, testFn, Sum.elim_inr, Sum.elim_inl, A.count,
      sampled_point, all_point] at hx
    exact many_bound P hp hx
  · intro i r
    have hx := hσ (Sum.inr (Sum.inr (i,r)))
    simp only [testSet, testFn, Sum.elim_inr, A.count, sampled_deficiency,
      sum_deficiency H] at hx
    exact spread_bound P (H.far (B i) (H.sizes i).le) hx

end RowSelection

theorem groups (β ι : Type*) [Fintype β] [Fintype ι] : GroupsAssertion β ι :=
  fun _ _ _ _ _ _ _ P H ↦ RowSelection.groups_of P H

end Rota.Full
