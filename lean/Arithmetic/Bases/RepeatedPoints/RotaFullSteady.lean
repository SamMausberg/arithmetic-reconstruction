import Arithmetic.Bases.RepeatedPoints.RotaFullNorm

/-! Simultaneous near-balance on the whole row and on its active pool. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

namespace Config
variable (X : Config M B n d L h k m) (g : Shuffle β h)

lemma net_gap_difference (i : ι) {p : β} (hp : p ∈ ultra B n L)
    {s t : Block L h} (hs : s ∈ X.passive i) (ht : t ∈ X.passive i) :
    X.net g i p s - X.net g i p t =
      ((bit (X.gap p = t.1) - bit (X.gap p = s.1)) *
        gapWeight B n L (X.activeFlag i) p) / h := by
  by_cases he : X.gap p = s.1 ∨ X.gap p = t.1
  · have hm : X.missingMass g i p * freq B p =
        if X.activeFlag i then (n:ℝ)/L else 0 := by
      rcases he with hx | hx
      · exact X.mass_gap g hp hs hx
      exact X.mass_gap g hp ht hx
    have hA : (freq B p:ℝ) * (1-X.missingMass g i p) =
        freq B p - (if X.activeFlag i then (n:ℝ)/L else 0) := by linarith only [hm]
    unfold net nominal
    rw [if_pos hp,if_pos hp,gapCost,gapCost,← sub_div,← sub_div,div_div,hA]
    unfold gapWeight
    ring
  push_neg at he
  simp [net,nominal,hp,gapCost,he.1,he.2]

lemma variation_ultra (i : ι) {s t : Block L h} (hs : s ∈ X.passive i)
    (ht : t ∈ X.passive i) :
    |∑ p ∈ (X.base i ∩ ultra B n L).toFinset, (X.net g i p s - X.net g i p t)| ≤
      8*((n:ℝ)/k^5) := by
  have hr := X.gap_difference i (X.activeFlag i) t.1 s.1
  rw [Finset.sum_congr rfl (fun p hp ↦ X.net_gap_difference g i
    (show p ∈ ultra B n L from (mem_toFinset.mp hp).2) hs ht)]
  rw [← Finset.sum_div,abs_div,abs_of_pos X.par.rhp]
  refine (div_le_self (abs_nonneg _) ?_).trans hr
  exact_mod_cast (show 1 ≤ h from X.par.hpos)

lemma variation_ord (hg : Fair X g) (i : ι) (S : Set β)
    (hS : S = X.base i \ ultra B n L ∨ S = X.eligible i) (s t : Block L h) :
    |∑ p ∈ S.toFinset, (X.net g i p s - X.net g i p t)| ≤ 4*((n:ℝ)/k^10) := by
  let z : ℝ := 1 - if X.activeFlag i then 1/(L:ℝ) else 0
  have hz : 1/2 ≤ z := by
    unfold z
    split
    · have h₁ : 1/(L:ℝ) ≤ 1/2 := one_div_le_one_div_of_le
        (by norm_num) (by linarith only [X.par.rL])
      linarith only [h₁]
    norm_num
  have he (p : β) (hp : p ∈ S.toFinset) : X.net g i p s - X.net g i p t =
      (X.price p (slot s) (g p) - X.price p (slot t) (g p)) / z := by
    have h1 := mem_toFinset.mp hp
    have hu : p ∉ ultra B n L := by
      rcases hS with rfl | rfl
      · exact h1.2
      exact (X.eligible_info h1).2.1.1
    simp only [net,X.mass_regular g i hu,nominal,if_neg hu, ← sub_div,z]
  rw [Finset.sum_congr rfl he,← Finset.sum_div,abs_div,abs_of_pos
    (lt_of_lt_of_le (by norm_num) hz)]
  have hden := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hz
  rw [div_le_iff₀ hden]
  have hbound := hg.variation i S hS (slot s) (slot t)
  linarith only [hbound,mul_le_mul_of_nonneg_left hz (show 0 ≤ (n:ℝ)/k^10 by positivity)]

lemma variation_net (hg : Fair X g) (i : ι) (S : Set β)
    (hS : S = X.base i ∨ S = X.eligible i) {s t : Block L h}
    (hs : s ∈ X.passive i) (ht : t ∈ X.passive i) :
    |∑ p ∈ S.toFinset, (X.net g i p s - X.net g i p t)| ≤ 12*((n:ℝ)/k^5) := by
  have hpow : (n:ℝ)/k^10 ≤ (n:ℝ)/k^5 := div_le_div_of_nonneg_left
    (by positivity) (by have := X.par.rkp; positivity) (pow_le_pow_right₀ X.par.rk1 (by decide))
  rcases hS with rfl | rfl
  · let f := fun p ↦ X.net g i p s - X.net g i p t
    have he : (X.base i).toFinset =
        (X.base i \ ultra B n L).toFinset ∪ (X.base i ∩ ultra B n L).toFinset := by
      ext p
      simp only [mem_toFinset,Finset.mem_union,mem_diff,mem_inter_iff]
      tauto
    have hd : Disjoint (X.base i \ ultra B n L).toFinset (X.base i ∩ ultra B n L).toFinset :=
      Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (mem_toFinset.mp h₁).2 (mem_toFinset.mp h₂).2
    rw [he,Finset.sum_union hd]
    have ho : |∑ p ∈ (X.base i \ ultra B n L).toFinset,
        (X.net g i p s - X.net g i p t)| ≤ 4*((n:ℝ)/k^10) := by
      have hh : (X.base i \ ultra B n L).toFinset =
          @Set.toFinset β (X.base i \ ultra B n L) (@Subtype.fintype β _ (fun _ => Classical.propDecidable _) _) := by ext; simp
      rw [hh]
      exact X.variation_ord g hg i _ (.inl rfl) s t
    refine (abs_add_le _ _).trans ((add_le_add ho (X.variation_ultra g i hs ht)).trans ?_)
    linarith only [hpow]
  refine (X.variation_ord g hg i _ (.inr rfl) s t).trans ?_
  linarith only [hpow,show 0 ≤ (n:ℝ)/k^5 by positivity]

lemma steady_pilot (hg : Fair X g) (i : ι) (S : Set β)
    (hS : S = X.base i ∨ S = X.eligible i) :
    X.steady (X.pilot g) i S (tol n k L 180) := by
  intro s hs t ht
  have hcard : (S.ncard:ℝ) ≤ n := by
    rcases hS with rfl | rfl
    · exact_mod_cast X.base_le i
    exact_mod_cast X.elig_le i
  let a := (k:ℝ) * L^200
  have hL := X.par.rLp
  have hk := X.par.rkp
  have ha : 0 < a := by unfold a; positivity
  have hbound (r : Block L h) (hr : r ∈ X.passive i) :
      |(∑ p ∈ S.toFinset, X.pilot g i p r) - ∑ p ∈ S.toFinset, X.net g i p r| ≤ (n:ℝ)/a := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (fun p _ ↦ X.pilot_near g i p r hr)).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', ← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right hcard ha.le
  have net := X.variation_net g hg i S hS hs ht
  rw [Finset.sum_sub_distrib] at net ⊢
  have hn : (n:ℝ)/k^5 ≤ (n:ℝ)/a := by
    apply div_le_div_of_nonneg_left (by positivity) ha
    calc
      a ≤ (k:ℝ)*k := mul_le_mul_of_nonneg_left (X.par.rlp (by decide)) hk.le
      _ ≤ (k:ℝ)^5 := by rw [← sq]; exact pow_le_pow_right₀ X.par.rk1 (by decide)
  have htol : 14 * ((n:ℝ)/a) ≤ tol n k L 180 := by
    have h20 : (14:ℝ) ≤ (L:ℝ)^20 :=
      le_trans (by linarith only [X.par.rL] : (14:ℝ) ≤ L)
        (by simpa using pow_le_pow_right₀ X.par.rL1 (show 1 ≤ 20 by decide))
    unfold tol a
    field_simp
    linarith only [h20,mul_le_mul_of_nonneg_left h20 (Nat.cast_nonneg n)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hbound s hs)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hbound t ht)
  obtain ⟨h₅,h₆⟩ := abs_le.mp net
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₆,hn,htol]

end Config
end Rota.Full
