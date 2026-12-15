import Arithmetic.Rank.Expansion.RankExpanderUniform
import Arithmetic.Rank.Expansion.RankExpanderVolume

/-!
The potential estimate for a contraction in the commutant.
The additive constant may depend on the tuple and the initial subspace.
No such constant appears in the final rank inequality.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n r : ℕ}

def Central (U : ι → End ℂ V) (S : End ℂ V) :=
  ∀ a, Commute S (U a) ∧ Commute S (U a).adjoint

structure Scale (U : ι → End ℂ V) (L : ℝ) (S : End ℂ V) : Prop where
  positive : 0 ≤ L
  injective : Function.Injective S
  central : Central U S
  contraction : ∀ x, ‖S x‖ ≤ ‖x‖
  bound : ∀ x, x ≠ 0 → Real.log ‖x‖ - Real.log ‖S x‖ ≤ L

lemma Central.gram_commute {U : ι → End ℂ V} {S : End ℂ V}
    (h : Central U S) : Central U (gram S) := by
  intro a
  have hu := (h a).1
  have hv := (h a).2
  rw [← LinearMap.star_eq_adjoint] at hv
  change Commute (S.adjoint * S) (U a) ∧ Commute (S.adjoint * S) (U a).adjoint
  rw [← LinearMap.star_eq_adjoint,← LinearMap.star_eq_adjoint]
  exact ⟨(commute_star_comm.mpr hv).mul_left hu,hu.star_star.mul_left hv⟩

lemma orthogonal_cut {S T : End ℂ V} (hc : Commute (gram S) T)
    {b : Fin n → V} (hd : Diagonal S b) {j k : Fin n}
    (h : ‖S (b k)‖ < ‖S (b j)‖) :
    ⟪b j,T (b k)⟫_ℂ = 0 := by
  have he := gram_symm S (b j) (T (b k))
  have hm : gram S (T (b k)) = T (gram S (b k)) := DFunLike.congr_fun hc.eq _
  rw [hm,hd j,hd k,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal] at he
  have hn : ((‖S (b j)‖ ^ 2 : ℝ) : ℂ) ≠ ((‖S (b k)‖ ^ 2 : ℝ) : ℂ) := by
    apply Complex.ofReal_injective.ne
    exact ne_of_gt (by nlinarith [norm_nonneg (S (b k))])
  exact (mul_eq_mul_right_iff.mp he).resolve_left hn

lemma aligned_of_jump {U : ι → End ℂ V} {S : End ℂ V} (hc : Central U S)
    {b : Fin n → V} (hb : Orthonormal ℂ b) (hs : Function.Injective S)
    (hd : Diagonal S b) (hm : Antitone (fun i => ‖S (b i)‖)) {i : Fin n}
    (hi : 0 < jump (fun j => - Real.log ‖S (b j)‖) i) : Aligned U b i := by
  have hw : Monotone (fun j => - Real.log ‖S (b j)‖) :=
    fun _ j hj => neg_le_neg (Real.log_le_log (lengths_pos hs hb j) (hm hj))
  intro a j k hj hk
  have hlt : ‖S (b k)‖ < ‖S (b j)‖ := by
    by_contra! h
    exact (jump_strict hw hi hj hk).not_ge
      (neg_le_neg (Real.log_le_log (lengths_pos hs hb j) h))
  exact ⟨orthogonal_cut (hc.gram_commute a).1 hd hlt,
    orthogonal_cut (hc.gram_commute a).2 hd hlt⟩

lemma row_length {S : End ℂ V} (hs : Function.Injective S) {b : Fin n → V}
    (hb : Orthonormal ℂ b) (hd : Diagonal S b) (i : Fin n) (x : V) :
    ‖⟪b i,x⟫_ℂ‖ * ‖S (b i)‖ ≤ ‖S x‖ := by
  have he : ⟪gram S (b i),x⟫_ℂ = ⟪S (b i),S x⟫_ℂ :=
    LinearMap.adjoint_inner_left S x (S (b i))
  rw [hd i,inner_smul_left,Complex.conj_ofReal] at he
  have hh := norm_inner_le_norm (𝕜 := ℂ) (S (b i)) (S x)
  rw [← he,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
  apply le_of_mul_le_mul_left _ (lengths_pos hs hb i)
  nlinarith only [hh]

lemma det_bound {A : Matrix (Fin r) (Fin r) ℂ} {u v : Fin r → ℝ}
    (hu : ∀ i, 0 < u i) (ha : ∀ i j, ‖A i j‖ * u i ≤ v j) :
    ‖A.det‖ * (∏ i, u i) ≤ (Fintype.card (Equiv.Perm (Fin r)) : ℝ) * (∏ j, v j) := by
  rw [Matrix.det_apply]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (prod_nonneg (fun i _ => (hu i).le))).trans ?_
  rw [sum_mul]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro σ _
  rw [norm_units_zsmul,norm_prod,← Equiv.prod_comp σ u,← prod_mul_distrib]
  exact prod_le_prod (fun i _ => mul_nonneg (norm_nonneg _) (hu _).le) (fun i _ => ha _ _)

lemma log_det_bound {A : Matrix (Fin r) (Fin r) ℂ} {u v : Fin r → ℝ} {c : ℝ}
    (hc : 0 < c) (hu : ∀ i, 0 < u i) (hv : ∀ i, 0 < v i)
    (h : c ≤ ‖A.det‖) (ha : ∀ i j, ‖A i j‖ * u i ≤ v j) :
    Real.log c + (∑ i, Real.log (u i)) ≤
      Real.log (Fintype.card (Equiv.Perm (Fin r)) : ℝ) + (∑ j, Real.log (v j)) := by
  have hp : 0 < ∏ i, u i := prod_pos fun i _ => hu i
  have hq : 0 < ∏ i, v i := prod_pos fun i _ => hv i
  have hn : 0 < (Fintype.card (Equiv.Perm (Fin r)) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hh := Real.log_le_log (mul_pos hc hp)
    ((mul_le_mul_of_nonneg_right h hp.le).trans (det_bound hu ha))
  rwa [Real.log_mul hc.ne' hp.ne',Real.log_mul hn.ne' hq.ne',
    Real.log_prod _ _ (fun i _ => (hu i).ne'),Real.log_prod _ _ (fun i _ => (hv i).ne')] at hh

theorem potential_lower {U : ι → End ℂ V} {D : ℝ} {X : Submodule ℂ V}
    (hd : ∀ Y, Stable U Y → defect X Y ≤ D) :
    ∃ C : ℝ, ∀ L S, Scale U L S → -(D * L) - C ≤ potential S X := by
  let n := finrank ℂ V
  let r := finrank ℂ X
  have hn : finrank ℂ V = n := rfl
  have hr : finrank ℂ X = r := rfl
  obtain ⟨c,hc,hc'⟩ := uniform_minor hd hn hr
  let M := Real.log (Fintype.card (Equiv.Perm (Fin r)) : ℝ)
  refine ⟨2 * (M - Real.log c),?_⟩
  intro L S hs
  have hi := hs.injective
  have hi' : Function.Injective (S.comp X.subtype) := hi.comp X.subtype_injective
  obtain ⟨b,hb,he,hm⟩ := singular_basis S hn
  obtain ⟨q,hq,hq',_⟩ := singular_basis (S.comp X.subtype) hr
  obtain ⟨f,hf,hdet⟩ := hc' b q hb hq
  have hminor := log_det_bound hc (fun i => lengths_pos hi hb (f i)) (lengths_pos hi' hq)
    hdet (fun i j => row_length hi hb he (f i) (q j))
  have hD : 0 ≤ D := by
    have h := hd ⊥ (by intro a x hx; simp only [Submodule.mem_bot] at *; simp [hx])
    simp [defect] at h
    exact le_trans (by positivity) h
  let w : Fin n → ℝ := fun i => -Real.log ‖S (b i)‖
  have hw : Monotone w :=
    fun _ j hj => neg_le_neg (Real.log_le_log (lengths_pos hi hb j) (hm hj))
  have hw' : ∀ i, 0 ≤ w i := by
    intro i
    exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _)
      ((hs.contraction _).trans_eq (hb.norm_eq_one i)))
  have hwL : ∀ i, w i ≤ L := by
    intro i
    simpa [w,hb.norm_eq_one] using hs.bound (b i) (hb.ne_zero i)
  have hwf := weight_bound f hw hw' hwL hD hs.positive
    (fun i hi => hf i (aligned_of_jump hs.central hb hs.injective he hm hi))
  simp only [w,sum_neg_distrib] at hwf
  rw [potential,vol_eq_sum hi' hr hq hq',vol_eq_sum hi hn hb he]
  dsimp only [M]
  linarith

end RankExpander
