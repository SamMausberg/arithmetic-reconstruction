import Arithmetic.Bases.RepeatedPoints.RotaFullUltra

/-! The weighted gap estimates survive the deterministic changes. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

omit [Fintype β] in
lemma sum_near_subset {A B C : Finset β} (f : β → ℝ)
    (hA : ∀ p ∈ A, f p ≤ 1) (hB : ∀ p ∈ B, 0 ≤ f p)
    (h : ∀ p ∈ A, p ∉ B → p ∈ C) :
    (∑ p ∈ A, f p) ≤ (∑ p ∈ B, f p) + C.card := by
  have hlt : A \ B ⊆ C := fun p hp ↦ h p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2
  have h1 := Finset.sum_le_sum (s:=A \ B) fun p hp ↦ hA p (Finset.mem_sdiff.mp hp).1
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at h1
  have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f:=f)
    (Finset.inter_subset_right (s₁:=A) (s₂:=B)) (fun p hp _ ↦ hB p hp)
  have hc : ((A \ B).card:ℝ) ≤ C.card := by exact_mod_cast Finset.card_le_card hlt
  have he := Finset.sum_sdiff (f:=f) (Finset.inter_subset_left (s₁:=A) (s₂:=B))
  rw [show A \ (A ∩ B) = A \ B by ext; simp] at he
  linarith only [h1,h2,hc,he]

namespace Config
variable (X : Config M B n d L h k m)

include X in
lemma gap_den (a : Bool) {p : β} (hp : p ∈ ultra B n L) :
    (n:ℝ)/2 ≤ (freq B p:ℝ) - (if a then (n:ℝ)/L else 0) ∧
    (n:ℝ)-freq B p ≤ (n:ℝ)/2 := by
  have hL := X.par.rLp
  have hn := X.par.rnp
  have hu : (n:ℝ)/(L:ℝ) ≤ n/4 := by
    rw [div_le_div_iff₀ hL (by norm_num)]
    nlinarith only [mul_le_mul_of_nonneg_left X.par.rL hn.le,hn]
  have hq := mul_le_mul_of_nonneg_right X.par.rL1 (sub_nonneg.mpr (X.freq_real p))
  have hp' := gap_proportion hp
  cases a <;> simp only [Bool.false_eq_true, if_true, if_false] <;>
    constructor <;> linarith only [hL,hn,hu,hq,hp']

include X in
lemma gap_range (a : Bool) {p : β} (hp : p ∈ ultra B n L) :
    0 ≤ gapWeight B n L a p ∧ gapWeight B n L a p ≤ 1 := by
  have hden := X.gap_den a hp
  have hpos := lt_of_lt_of_le (by have := X.par.rnp; positivity : (0:ℝ) < n/2) hden.1
  exact ⟨div_nonneg (sub_nonneg.mpr (X.freq_real p)) hpos.le,
    (div_le_one hpos).mpr (hden.2.trans hden.1)⟩

lemma gap_near (i : ι) (a : Bool) (g : Fin L × Bool) :
    |(∑ p ∈ (X.base i ∩ ultra B n L).toFinset,
       bit (X.gap p = g) * gapWeight B n L a p)
      - (∑ p ∈ (B i ∩ ultra B n L).toFinset, gapWeight B n L a p) / (2 * L)| ≤
      4 * ((n : ℝ) / k^5) := by
  let A := (X.base i ∩ ultra B n L).toFinset.filter (fun p ↦ X.gap p = g)
  let B' := (B i ∩ ultra B n L ∩ {p | X.old p = g}).toFinset
  let C := (X.fixed i ∪ {p | X.gap p ≠ X.old p}).toFinset
  let f := gapWeight B n L a
  have hA (p : β) (hp : p ∈ A) := X.gap_range a
    (show p ∈ ultra B n L from (mem_toFinset.mp (Finset.mem_filter.mp hp).1).2)
  have hB (p : β) (hp : p ∈ B') := X.gap_range a
    (show p ∈ ultra B n L from (mem_toFinset.mp hp).1.2)
  have h1 : (∑ p ∈ A, f p) ≤ (∑ p ∈ B', f p) + C.card := by
    apply sum_near_subset f (fun p hp ↦ (hA p hp).2) (fun p hp ↦ (hB p hp).1)
    intro p hp hv
    obtain ⟨hx,he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb,hu⟩ := mem_toFinset.mp hx
    exact mem_toFinset.mpr (.inr fun hn ↦ hv (mem_toFinset.mpr ⟨⟨hb.1,hu⟩,hn.symm.trans he⟩))
  have h2 : (∑ p ∈ B', f p) ≤ (∑ p ∈ A, f p) + C.card := by
    apply sum_near_subset f (fun p hp ↦ (hB p hp).2) (fun p hp ↦ (hA p hp).1)
    intro p hp hv
    obtain ⟨⟨hb,hu⟩,he⟩ := mem_toFinset.mp hp
    by_cases hf : p ∈ X.fixed i
    · exact mem_toFinset.mpr (.inl hf)
    exact mem_toFinset.mpr (.inr fun hn ↦ hv (Finset.mem_filter.mpr
      ⟨mem_toFinset.mpr ⟨⟨hb,hf⟩,hu⟩,hn.trans he⟩))
  have hC : k^20 * C.card ≤ 3*n := by
    have hle : C.card ≤ (X.fixed i).ncard + {p | X.gap p ≠ X.old p}.ncard := by
      unfold C
      rw [← Set.ncard_eq_toFinset_card']
      exact Set.ncard_union_le _ _
    refine (Nat.mul_le_mul_left _ hle).trans ?_
    rw [Nat.mul_add]
    have := X.fixed_small i
    have := X.flats.change
    omega
  have hCr : (C.card:ℝ) ≤ 3*((n:ℝ)/k^5) := by
    have hl : k^5 * C.card ≤ 3*n := le_trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right X.par.kpos (by norm_num))) hC
    rw [← mul_div_assoc, le_div_iff₀ (by have := X.par.kpos; positivity), mul_comm]
    exact_mod_cast hl
  have horig : |(∑ p ∈ B', f p) -
      (∑ p ∈ (B i ∩ ultra B n L).toFinset, f p)/(2*(L:ℝ))| ≤ (n:ℝ)/k^5 :=
    X.groups.weighted i a g
  have heq : (∑ p ∈ (X.base i ∩ ultra B n L).toFinset,
      bit (X.gap p = g) * gapWeight B n L a p) = ∑ p ∈ A, f p := by
    unfold A
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : X.gap p = g <;> simp [f,hp]
  rw [heq]
  change |(∑ p ∈ A, f p) - (∑ p ∈ (B i ∩ ultra B n L).toFinset, f p)/(2*(L:ℝ))| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h1,h2,hCr,(abs_le.mp horig).1,(abs_le.mp horig).2]

lemma gap_difference (i : ι) (a : Bool) (g t : Fin L × Bool) :
    |∑ p ∈ (X.base i ∩ ultra B n L).toFinset,
      (bit (X.gap p = g) - bit (X.gap p = t)) * gapWeight B n L a p| ≤
       8*((n:ℝ)/k^5) := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (X.gap_near i a g)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (X.gap_near i a t)
  exact abs_le.mpr ⟨by linarith only [h₁,h₄],by linarith only [h₂,h₃]⟩

end Config
end Rota.Full
