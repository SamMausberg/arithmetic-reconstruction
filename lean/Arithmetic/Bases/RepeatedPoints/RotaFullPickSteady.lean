import Arithmetic.Bases.RepeatedPoints.RotaFullLabel

/-! Deterministic control of the passive weight balance when a small number
of labels are removed from a row. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

lemma cover_card (T : Set β) (C : ι → Set β) (hv : ∀ p ∈ T, ∃ i, p ∈ C i) :
    (T.ncard:ℝ) ≤ ∑ i, ((C i).ncard:ℝ) := by
  simp_rw [← sum_bit_set]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun p _ ↦ (bit_mono (hv p)).trans (bit_exists_le _)

def drift (n k L : ℕ) : ℝ := (2*(n:ℝ)/k)*(2*(L:ℝ)^6/k)

lemma tol_jump (P : Params n d L h k m) {a b : ℕ} (ha : a ≤ 170) (hab : a < b) :
    2 * tol n k L b + 2*((n:ℝ)/k^10) + drift n k L ≤ tol n k L a := by
  have hn := P.rnp
  have hk := P.rkp
  have hL := P.rLp
  have h₁ : 100*tol n k L b ≤ tol n k L a := by
    have hh : 100*(L:ℝ)^a ≤ L^b := by
      calc
        _ ≤ (L:ℝ)*L^a := mul_le_mul_of_nonneg_right (by linarith only [P.rL]) (by positivity)
        _ = (L:ℝ)^(a+1) := (pow_succ' _ _).symm
        _ ≤ _ := pow_le_pow_right₀ P.rL1 hab
    unfold tol
    field_simp
    linarith only [hh]
  have h₂ : 100*((n:ℝ)/k^10) ≤ tol n k L a := by
    have hh : 100*(L:ℝ)^a ≤ k^9 := by
      calc
        _ ≤ (k:ℝ) := by
          linarith only [P.Lr (q:=a) (by omega),show (0:ℝ) ≤ (L:ℝ)^a by positivity]
        _ ≤ _ := by simpa using pow_le_pow_right₀ P.rk1 (by decide : (1:ℕ) ≤ 9)
    unfold tol
    field_simp
    linarith only [hh]
  have h₃ : 100*drift n k L ≤ tol n k L a := by
    have hh := P.Lr (q:=a+6) (by omega)
    rw [pow_add] at hh
    have hh' : (0:ℝ) ≤ (L:ℝ)^a*L^6 := by positivity
    unfold drift tol
    field_simp
    linarith only [hh,hh']
  have ht : 0 ≤ tol n k L a := by unfold tol; positivity
  linarith only [h₁,h₂,h₃,ht]

lemma tol_buffer (P : Params n d L h k m) :
    tol n k L 170 + drift n k L ≤ tol n k L 160 := by
  have h₁ : 0 ≤ tol n k L 170 := by unfold tol; positivity
  have h₂ : 0 ≤ (n:ℝ)/k^10 := by positivity
  linarith only [tol_jump P (a:=160) (b:=170) (by decide) (by decide),h₁,h₂]

variable (X : Config M B n d L h k m) (Y : Template X)

lemma steady_diff {i : ι} {S T : Set β} {a b : ℝ} (ht : T ⊆ S)
    (hs : X.steady Y.w i S a) (hu : X.steady Y.w i T b) :
    X.steady Y.w i (S \ T) (a+b) := by
  intro s h₁ t h₂
  have he : (S \ T).toFinset = S.toFinset \ T.toFinset := by ext; simp
  have hts : T.toFinset ⊆ S.toFinset :=
    fun _ h ↦ Set.mem_toFinset.mpr (ht (Set.mem_toFinset.mp h))
  have h := (abs_sub _ _).trans (add_le_add (hs s h₁ t h₂) (hu s h₁ t h₂))
  rw [← Finset.sum_sdiff_eq_sub hts, ← he] at h
  simpa only [← Set.toFinite_toFinset] using h

lemma steady_small {i : ι} {T : Set β} (ht : T ⊆ X.base i)
    (hc : (T.ncard:ℝ) ≤ 2*(n:ℝ)/k) : X.steady Y.w i T (drift n k L) := by
  intro s hs t hh
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p ∈ T.toFinset, 2*(L:ℝ)^6/k := by
      apply Finset.sum_le_sum
      intro p hp
      have hb := ht (Set.mem_toFinset.mp hp)
      obtain ⟨h₁,h₂⟩ := bound_weight X Y hb hs
      obtain ⟨h₃,h₄⟩ := bound_weight X Y hb hh
      exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩
    _ = (T.ncard:ℝ)*(2*(L:ℝ)^6/k) := by
      rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

lemma steady_mono {i : ι} {T : Set β} {a b : ℝ}
    (hs : X.steady Y.w i T a) (hab : a ≤ b) : X.steady Y.w i T b :=
  fun s h₁ t h₂ ↦ (hs s h₁ t h₂).trans hab

end Rota.Full.Pick
