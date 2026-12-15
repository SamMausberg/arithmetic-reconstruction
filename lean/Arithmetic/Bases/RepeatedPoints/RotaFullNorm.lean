import Arithmetic.Bases.RepeatedPoints.RotaFullNominal

/-! Removing the active region and one buffer slot from each row. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

namespace Config
variable (X : Config M B n d L h k m) (g : Shuffle β h)

def activeFlag (i : ι) := decide (∃ r, i ∈ X.A r)

def missingMass (i : ι) (p : β) :=
  ∑ s ∈ (X.free i).toFinset, X.nominal g p s

def net (i : ι) (p : β) (s : Block L h) :=
  X.nominal g p s / (1 - X.missingMass g i p)

def pilot (i : ι) (p : β) (s : Block L h) :=
  if s ∈ X.passive i then
    X.nominal g p s / (1 - X.missingMass g i p - X.nominal g p (X.buffer i))
  else 0

lemma mass_regular (i : ι) {p : β} (hp : p ∉ ultra B n L) :
    X.missingMass g i p = if X.activeFlag i then 1/(L:ℝ) else 0 := by
  by_cases h : ∃ r, i ∈ X.A r
  · have ha : X.activeFlag i = true := decide_eq_true h
    obtain ⟨r,hr⟩ := h
    rw [missingMass,X.sum_free hr,if_pos ha]
    simp only [nominal,if_neg hp,slot_of]
    exact X.price_sum p g
  simp [activeFlag,h,missingMass,X.no_free h]

lemma mass_gap {i : ι} {p : β} {s : Block L h}
    (hp : p ∈ ultra B n L) (hs : s ∈ X.passive i) (hg : X.gap p = s.1) :
    X.missingMass g i p * freq B p = if X.activeFlag i then (n:ℝ)/L else 0 := by
  by_cases hA : ∃ r, i ∈ X.A r
  · have ha : X.activeFlag i = true := decide_eq_true hA
    obtain ⟨r,hr⟩ := hA
    have he (z : Slot h) : X.gap p ≠ (blockAt r z).1 := by
      intro h1
      have hx : s.1.1 = r := congrArg Prod.fst (hg.symm.trans h1)
      exact (X.passive_iff i s |>.mp hs).2 (hx.symm ▸ hr)
    rw [missingMass,X.sum_free hr,if_pos ha]
    simp only [nominal,if_pos hp,gapCost,bit_of_false (he _),zero_mul,sub_zero,
      Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card_slot,Nat.cast_mul,Nat.cast_ofNat]
    have hL := X.par.rLp
    have hh := X.par.rhp
    have hfr := X.freq_pos p
    rw [← X.par.rblocks]
    field_simp
  simp [activeFlag,hA,missingMass,X.no_free hA]

lemma mass_bound (i : ι) (p : β) :
    0 ≤ X.missingMass g i p ∧ X.missingMass g i p ≤ 2/(L:ℝ) := by
  have hL := X.par.rLp
  have hk := X.par.rkp
  refine ⟨Finset.sum_nonneg fun _ _ ↦ (X.nominal_pos _ _ _).le,?_⟩
  by_cases hp : p ∈ ultra B n L
  · have hh := Finset.sum_le_sum (s:=(X.free i).toFinset) (fun s _ ↦
      show X.nominal g p s ≤ 2/(k:ℝ) by simpa [nominal,hp] using (X.gapCost_bound hp s).2)
    rw [Finset.sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card'] at hh
    refine hh.trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ hk hL]
    have hc : ((X.free i).ncard:ℝ) ≤ 2*h := by exact_mod_cast X.bound_free i
    linarith only [mul_le_mul_of_nonneg_right hc hL.le,X.par.rblocks]
  rw [X.mass_regular g i hp]
  split
  · exact div_le_div_of_nonneg_right (by norm_num) hL.le
  positivity

lemma large_mass (i : ι) (p : β) :
    1/2 ≤ 1 - X.missingMass g i p - X.nominal g p (X.buffer i) ∧
      1/2 ≤ 1 - X.missingMass g i p := by
  have h1 : 2/(L:ℝ) ≤ 1/100 := by
    rw [div_le_iff₀ X.par.rLp]
    linarith only [X.par.rL]
  have h2 := (X.mass_bound g i p).2.trans h1
  constructor <;> linarith only [h2,X.nominal_small g p (X.buffer i)]

lemma pilot_total (i : ι) (p : β) : ∑ s, X.pilot g i p s = 1 := by
  let K := (X.free i).toFinset
  have he : Finset.univ.filter (· ∈ X.passive i) =
      Finset.univ \ insert (X.buffer i) K := by ext; simp [K,passive]
  have h1 := Finset.sum_sdiff (f:=X.nominal g p)
    (Finset.subset_univ (insert (X.buffer i) K))
  have hb : X.buffer i ∉ K := fun hh ↦ X.buffer_not_free i (mem_toFinset.mp hh)
  rw [Finset.sum_insert hb, X.nominal_total] at h1
  unfold pilot
  rw [← Finset.sum_filter,he,← Finset.sum_div]
  have hd : 0 < 1 - X.missingMass g i p - X.nominal g p (X.buffer i) :=
    lt_of_lt_of_le (by norm_num) (X.large_mass g i p).1
  rw [div_eq_iff hd.ne']
  change _ + (_ + X.missingMass g i p) = _ at h1
  linarith only [h1]

lemma pilot_range (i : ι) (p : β) (s : Block L h) (hs : s ∈ X.passive i) :
    X.nominal g p s ≤ X.pilot g i p s ∧ X.pilot g i p s ≤ 2 * X.nominal g p s := by
  rw [pilot,if_pos hs]
  have hl := (X.large_mass g i p).1
  have hd := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hl
  have hu : 1-X.missingMass g i p-X.nominal g p (X.buffer i) ≤ 1 := by
    linarith only [(X.mass_bound g i p).1, X.nominal_pos g p (X.buffer i)]
  have hp := (X.nominal_pos g p s).le
  rw [le_div_iff₀ hd,div_le_iff₀ hd]
  exact ⟨mul_le_of_le_one_right hp hu,by linarith only [mul_le_mul_of_nonneg_left hl hp]⟩

lemma pilot_near (i : ι) (p : β) (s : Block L h) (hs : s ∈ X.passive i) :
    |X.pilot g i p s - X.net g i p s| ≤ 1 / ((k:ℝ)*L^200) := by
  let a := X.nominal g p s
  let b := X.nominal g p (X.buffer i)
  let c := 1 - X.missingMass g i p
  have hb : 0 < b := X.nominal_pos g _ _
  have ha : 0 < a := X.nominal_pos g _ _
  obtain ⟨h₁,h₂⟩ := X.large_mass g i p
  change 1/2 ≤ c - b at h₁
  change 1/2 ≤ c at h₂
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) h₂
  have hd : 0 < c-b := lt_of_lt_of_le (by norm_num) h₁
  have he : a/(c-b)-a/c = a*b/((c-b)*c) := by field_simp; ring
  rw [pilot,if_pos hs,net]
  change |a / (c-b) - a/c| ≤ _
  rw [he,abs_of_pos (by positivity)]
  have h3 : 1/4 ≤ (c-b)*c := by
    linarith only [mul_le_mul h₁ h₂ (by norm_num) hd.le]
  have h4 : a*b ≤ ((L:ℝ)^6/k)*((L:ℝ)^6/k) :=
    mul_le_mul (X.nominal_range g p s).2 (X.nominal_range g p (X.buffer i)).2 hb.le
      (by positivity)
  refine (div_le_div₀ (by positivity) h4 (by norm_num : (0:ℝ) < 1/4) h3).trans ?_
  have hk := X.par.rkp
  have hL := X.par.rLp
  field_simp
  linarith only [X.par.Lr (q:=212) (by decide),hk]

lemma pilot_inactive (i : ι) (h0 : X.free i = ∅) (p : β) (s : Block L h)
    (hs : s ∈ X.passive i) :
    |X.pilot g i p s - X.nominal g p s| ≤ 1 / ((k:ℝ)*L^200) := by
  simpa [net,missingMass,h0] using X.pilot_near g i p s hs

end Config
end Rota.Full
