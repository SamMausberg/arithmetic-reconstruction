import Arithmetic.Bases.RepeatedPoints.RotaFullScale
import Arithmetic.Bases.RepeatedPoints.RotaFullPerm

/-! Initial gap choices. Each ultra point independently chooses one half-region.
The count in each region and the two weighted sums in each row are tested
simultaneously. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.RowSelection

variable {β ι : Type*} [Fintype β] [Fintype ι] {B : ι → Set β}
    {n d L h k m : ℕ}

lemma freq_sum (H : Inputs B n) :
    (∑ p, (freq B p : ℝ)) = (n:ℝ)*n := by
  simp_rw [freq, ← sum_bit_set, Set.mem_setOf_eq]
  rw [Finset.sum_comm]
  simp_rw [sum_bit_set, H.sizes]
  simp [H.rows]

lemma freq_le (H : Inputs B n) (p : β) : freq B p ≤ n := by
  rw [← H.rows, ← Nat.card_eq_fintype_card]
  exact ncard_le_card _

omit [Fintype β] [Fintype ι] in
lemma ultra_lower (P : Params n d L h k m) {p : β} (hp : p ∈ ultra B n L) :
    7*n ≤ 8*freq B p := by
  change 8*L*n < 8*L*freq B p + n at hp
  apply Nat.le_of_mul_le_mul_left _ P.Lpos
  nlinarith only [hp, Nat.le_mul_of_pos_left n P.Lpos]

lemma ultra_count (P : Params n d L h k m) (H : Inputs B n) :
    7*(ultra B n L).ncard ≤ 8*n := by
  let S := ultra B n L
  have h : (S.ncard:ℝ) * (7*n) ≤ 8 * ((n:ℝ)*n) := by
    calc
      _ = ∑ _p ∈ S.toFinset, (7:ℝ)*n := by
        rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
      _ ≤ ∑ p ∈ S.toFinset, (8:ℝ)*freq B p := Finset.sum_le_sum fun p hp ↦ by
        have h := ultra_lower P (show p ∈ ultra B n L from Set.mem_toFinset.mp hp)
        exact_mod_cast h
      _ ≤ ∑ p, (8:ℝ)*freq B p := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ ↦ by positivity)
      _ = _ := by rw [← Finset.mul_sum, freq_sum H]
  have hh : 7*(S.ncard:ℝ) ≤ 8*n := by
    apply le_of_mul_le_mul_right _ P.rnp
    linarith only [h]
  exact_mod_cast hh

lemma weight_range (P : Params n d L h k m) (H : Inputs B n)
    (a : Bool) {p : β} (hp : p ∈ ultra B n L) :
    0 ≤ gapWeight B n L a p ∧ gapWeight B n L a p ≤ 1 := by
  have lo : (7:ℝ)*n ≤ 8*freq B p := by exact_mod_cast ultra_lower P hp
  have hi : (freq B p:ℝ) ≤ n := by exact_mod_cast freq_le H p
  have hs : (if a then (n:ℝ)/L else 0) ≤ (n:ℝ)/8 := by
    split
    · exact div_le_div_of_nonneg_left P.rnp.le (by norm_num) (by linarith only [P.rL])
    · positivity
  have hd : 0 < (freq B p:ℝ) - (if a then (n:ℝ)/L else 0) := by
    linarith only [lo, hs, P.rnp]
  unfold gapWeight
  exact ⟨div_nonneg (sub_nonneg.mpr hi) hd.le,
    (div_le_iff₀ hd).mpr (by linarith only [lo,hs,P.rnp])⟩

abbrev GapTest (ι : Type*) (L : ℕ) := Fin L ⊕ (ι × Bool × Fin L × Bool)

lemma gap_tests (P : Params n d L h k m) (H : Inputs B n) :
    Fintype.card (GapTest ι L) ≤ (2*n)^10 := by
  simp only [GapTest, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, H.rows]
  have hLn := P.Lk.trans P.kn
  have hn := P.nbig
  calc
    _ ≤ n + n * (2 * (n * 2)) := by gcongr
    _ ≤ (2*n)^3 := by
      have h₁ : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) _
      have h₂ : n^2 ≤ n^3 := Nat.pow_le_pow_right P.npos (by decide)
      nlinarith only [h₁,h₂]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

lemma gap_avg [Nonempty (Fin L)] (r : Fin L) :
    (Law.uniform (Fin L × Bool)).avg (fun x ↦ bit (x.1 = r)) = (1:ℝ)/L := by
  have hL : (L:ℝ) ≠ 0 := by
    have h : 0 < L := Nat.zero_lt_of_lt r.isLt
    positivity
  simp only [Law.avg, Law.uniform, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [bit, Finset.sum_add_distrib]
  field_simp
  ring

lemma weight_avg [Nonempty (Fin L)] (g : Fin L × Bool) (z : ℝ) :
    (Law.uniform (Fin L × Bool)).avg (fun x ↦ if x = g then z else 0) =
      z/(2*L) := by
  simp [Law.avg, Law.uniform, div_eq_mul_inv, mul_comm, mul_left_comm]

lemma weight_filter (S : Set β) (gap : β → Fin L × Bool)
    (g : Fin L × Bool) (w : β → ℝ) :
    (∑ p ∈ S.toFinset, if gap p = g then w p else 0) =
      ∑ p ∈ (S ∩ {p | gap p = g}).toFinset, w p := by
  rw [← Finset.sum_filter]
  congr 1
  ext p
  simp

lemma gap_error (P : Params n d L h k m) :
    (L:ℝ) * ((↑(2*n:ℕ):ℝ) / k^10) ≤ (n:ℝ)/2 ∧
      (↑(2*n:ℕ):ℝ) / k^10 ≤ (n:ℝ)/k^5 := by
  have hn := P.rnp
  have hk := P.rkp
  have h : 4*(L:ℝ) ≤ k^10 := by
    have h₁ := P.Lr (q:=1) (by decide)
    rw [pow_one] at h₁
    have h₂ : (k:ℝ) ≤ k^10 := by
      simpa using pow_le_pow_right₀ P.rk1 (by decide : (1:ℕ) ≤ 10)
    linarith only [h₁,h₂,P.rLp]
  have h' : (2:ℝ) ≤ k^5 := by
    have h₁ : (k:ℝ) ≤ k^5 := by
      simpa using pow_le_pow_right₀ P.rk1 (by decide : (1:ℕ) ≤ 5)
    linarith only [h₁,P.rk]
  push_cast
  constructor
  · field_simp
    linarith only [h]
  · field_simp
    linarith only [h']

set_option maxHeartbeats 400000 in
lemma gaps (P : Params n d L h k m) (H : Inputs B n) :
    ∃ gap : β → Fin L × Bool,
      (∀ r, L * {p ∈ ultra B n L | (gap p).1 = r}.ncard ≤ 2*n) ∧
      GapBalance B n L k gap := by
  haveI : Nonempty (Fin L) := ⟨⟨0,P.Lpos⟩⟩
  let S := ultra B n L
  let T : GapTest ι L → Set β :=
    Sum.elim (fun _ ↦ S) (fun e ↦ B e.1 ∩ S)
  let f : GapTest ι L → β → (Fin L × Bool) → ℝ :=
    Sum.elim (fun r _ x ↦ bit (x.1 = r))
      (fun e p x ↦ if x = e.2.2 then gapWeight B n L e.2.1 p else 0)
  have hf (e) (p) (hp : p ∈ T e) (x) : 0 ≤ f e p x ∧ f e p x ≤ 1 := by
    rcases e with r|⟨i,a,g⟩
    · exact ⟨bit_nonneg _, bit_le_one _⟩
    · change p ∈ B i ∩ S at hp
      simp only [f, Sum.elim_inr]
      split
      · exact weight_range P H a hp.2
      · simp
  have hc : 7*S.ncard ≤ 8*n := ultra_count P H
  have ht (e) : (T e).ncard ≤ 2*n := by
    have hs : T e ⊆ S := by
      rcases e with r|e
      · exact Set.Subset.rfl
      · exact inter_subset_right
    exact (ncard_le_ncard hs).trans (by omega)
  obtain ⟨gap,_,hg⟩ := sample_poly (fun _ ↦ Law.uniform (Fin L × Bool)) T f k (2*n) hf
    (by have := P.kbig; omega) (P.kpow.trans (by omega)) (gap_tests P H) ht
  refine ⟨gap, fun r ↦ ?_, fun i a g ↦ ?_⟩
  · have h := (abs_le.mp (hg (Sum.inl r))).2
    simp only [T, f, Sum.elim_inl, Finset.sum_sub_distrib, gap_avg,
      Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', bit_sum] at h
    have h' := mul_le_mul_of_nonneg_left h P.rLp.le
    rw [mul_sub, ← mul_assoc (L:ℝ), mul_comm (L:ℝ) (S.ncard:ℝ), mul_assoc,
      mul_one_div_cancel P.rLp.ne', mul_one] at h'
    have hc' : 7*(S.ncard:ℝ) ≤ 8*n := by exact_mod_cast hc
    have hd : (L:ℝ)*{p ∈ S | (gap p).1 = r}.ncard ≤ 2*n := by
      linarith only [h',hc',(gap_error P).1,P.rnp]
    exact_mod_cast hd
  · have h := hg (Sum.inr (i,a,g))
    simp only [T, f, Sum.elim_inr, Finset.sum_sub_distrib, weight_avg] at h
    rw [weight_filter (B i ∩ S) gap g (gapWeight B n L a)] at h
    simpa only [S, div_eq_mul_inv, Finset.sum_mul, ← Set.toFinite_toFinset] using le_trans h (gap_error P).2

end Rota.Full.RowSelection
