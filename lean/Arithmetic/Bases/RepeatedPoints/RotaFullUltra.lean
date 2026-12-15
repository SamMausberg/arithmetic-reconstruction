import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
import Mathlib.Algebra.BigOperators.Field

/-! Filling one gap half-region with a prescribed deficit. -/
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

namespace Config
variable (X : Config M B n d L h k m)

include X in
private lemma extras_exist (p : β) : ∃ S : Set (Fin h), S.ncard = (n-freq B p)%h := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show (n - freq B p)%h ≤ (Finset.univ : Finset (Fin h)).card by
      rw [Finset.card_univ,Fintype.card_fin]
      exact (Nat.mod_lt _ X.par.hpos).le)
  exact ⟨s,by simpa using hs⟩

private def extras (p : β) : Set (Fin h) := (X.extras_exist p).choose

def debit (p : β) (s : Block L h) :=
  if X.gap p = s.1 then ((n-freq B p)/h + if s.2 ∈ X.extras p then 1 else 0) else 0

def gapTarget (p : β) (s : Block L h) := X.size s - X.debit p s

def gapCost (p : β) (s : Block L h) : ℝ :=
  ((n:ℝ)/k - bit (X.gap p = s.1) * (((n:ℝ)-freq B p)/h)) / freq B p

lemma debit_total (p : β) : ∑ s, X.debit p s = n-freq B p := by
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  have hs : (X.extras p).ncard = (n-freq B p)%h := (X.extras_exist p).choose_spec
  have hv : ∑ z : Fin h, (if z ∈ X.extras p then 1 else 0 : ℕ) = (n-freq B p)%h := by
    rw [← card_sum_univ]
    exact hs
  simp only [debit, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hv, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  exact Nat.div_add_mod _ _

include X in
lemma freq_real (p : β) : (freq B p:ℝ) ≤ n := by exact_mod_cast X.freq_le p

include X in
lemma freq_pos (p : β) : (0:ℝ) < freq B p := by exact_mod_cast X.input.support p

omit [Fintype β] [Fintype ι] in
lemma gap_proportion {p : β} (hp : p ∈ ultra B n L) :
    8*(L:ℝ)*((n:ℝ)-freq B p) ≤ n := by
  have hu : 8*(L:ℝ)*n < 8*(L:ℝ)*freq B p + n := by
    exact_mod_cast (show 8*L*n < 8*L*freq B p+n from hp)
  linarith only [hu]

include X in
lemma freq_half {p : β} (hp : p ∈ ultra B n L) :
    (n:ℝ) ≤ 2*freq B p := by
  have hle : (0:ℝ) ≤ (n:ℝ)-freq B p := sub_nonneg.mpr (X.freq_real p)
  nlinarith only [gap_proportion hp,mul_le_mul_of_nonneg_right X.par.rL1 hle,
    X.freq_pos p]

include X in
lemma deficit_bound {p : β} (hp : p ∈ ultra B n L) :
    ((n:ℝ)-freq B p)/h ≤ (n:ℝ)/(4*k) := by
  rw [div_le_div_iff₀ X.par.rhp (by have := X.par.rkp; positivity),← X.par.rblocks]
  linarith only [mul_le_mul_of_nonneg_right (gap_proportion hp) X.par.rhp.le]

lemma debit_close (p : β) (s : Block L h) : |(X.debit p s:ℝ) -
    bit (X.gap p = s.1) * (((n:ℝ)-freq B p)/h)| ≤ 1 := by
  by_cases hs : X.gap p = s.1
  · have hv := Nat.mod_lt (n-freq B p) X.par.hpos
    have he : (((n-freq B p)%h:ℕ):ℝ) + (h:ℝ)*(((n-freq B p)/h:ℕ):ℝ) = (n:ℝ)-freq B p := by
      rw [← Nat.cast_sub (X.freq_le p)]
      exact_mod_cast Nat.mod_add_div (n-freq B p) h
    have hrem : (((n-freq B p)%h:ℕ):ℝ) < h := by exact_mod_cast hv
    have h0 : 0 ≤ (((n-freq B p)%h:ℕ):ℝ) := by positivity
    have hh := X.par.rhp
    rw [debit,if_pos hs,bit_of_true hs,one_mul,Nat.cast_add]
    split
    · rw [Nat.cast_one,abs_le]
      constructor <;> field_simp <;> linarith only [he,hrem,h0,hh]
    rw [Nat.cast_zero,add_zero,abs_le]
    constructor <;> field_simp <;> linarith only [he,hrem,h0,hh]
  simp [debit,hs]

lemma debit_le {p : β} (hp : p ∈ ultra B n L) (s : Block L h) : X.debit p s ≤ X.size s := by
  have hu := (abs_le.mp (X.debit_close p s)).2
  have hs := (abs_le.mp (X.size_real s)).1
  have h1 : bit (X.gap p = s.1) * (((n:ℝ)-freq B p)/h) ≤ (n:ℝ)/(4*k) :=
    (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr (X.freq_real p)) (by positivity))
      (bit_le_one _)).trans (X.deficit_bound hp)
  have hn : 1000 ≤ (n:ℝ)/k := by
    rw [le_div_iff₀ X.par.rkp]
    simpa using X.par.Kr (q:=1) (by decide)
  have he : (n:ℝ)/(4*k) = ((n:ℝ)/k)/4 := by ring
  exact_mod_cast (show (X.debit p s:ℝ) ≤ X.size s by linarith only [hu,hs,h1,hn,he])

lemma target_total {p : β} (hp : p ∈ ultra B n L) : ∑ s, X.gapTarget p s = freq B p := by
  have hu := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
    (fun s _ ↦ Nat.sub_add_cancel (X.debit_le hp s))
  rw [Finset.sum_add_distrib,X.debit_total,X.groups.total] at hu
  unfold gapTarget
  have := X.freq_le p
  omega

lemma target_close {p : β} (hp : p ∈ ultra B n L) (s : Block L h) :
    |(X.gapTarget p s:ℝ) - freq B p * X.gapCost p s| ≤ 2 := by
  rw [gapTarget, Nat.cast_sub (X.debit_le hp s),gapCost,mul_div_cancel₀ _ (X.freq_pos p).ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp (X.debit_close p s)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (X.size_real s)
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

lemma gapCost_total (p : β) : ∑ s, X.gapCost p s = 1 := by
  have hhit : ∑ s : Block L h, bit (X.gap p = s.1) = (h:ℝ) := by
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    have hh : ∑ x : Fin L × Bool, bit (X.gap p = x) = 1 := by
      simpa [eq_comm] using sum_bit_set {x : Fin L × Bool | X.gap p = x}
    simp [hh]
  unfold gapCost
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    X.par.card_block, nsmul_eq_mul, ← Finset.sum_mul, hhit]
  have := X.par.rkp
  have := X.par.rhp
  have := X.freq_pos p
  field_simp
  ring

lemma gapCost_bound {p : β} (hp : p ∈ ultra B n L) (s : Block L h) :
    1/(2*(k:ℝ)) ≤ X.gapCost p s ∧ X.gapCost p s ≤ 2/k := by
  have ha := X.freq_pos p
  have hk := X.par.rkp
  have hn := X.par.rnp
  have hd := div_nonneg (sub_nonneg.mpr (X.freq_real p)) (Nat.cast_nonneg (α:=ℝ) h)
  have h1 := (mul_le_of_le_one_left hd (bit_le_one (X.gap p = s.1))).trans (X.deficit_bound hp)
  have h0 := mul_nonneg (bit_nonneg (X.gap p = s.1)) hd
  unfold gapCost
  rw [le_div_iff₀ ha, div_le_iff₀ ha]
  have h2 := div_le_div_of_nonneg_right (X.freq_real p) hk.le
  have h3 := div_le_div_of_nonneg_right (X.freq_half hp) hk.le
  rw [mul_div_assoc] at h3
  have he : (n:ℝ)/(4*k) = ((n:ℝ)/k)/4 := by ring
  rw [he] at h1
  rw [show 1/(2*(k:ℝ))*freq B p = ((freq B p:ℝ)/k)/2 by ring,
    show 2/(k:ℝ)*freq B p = 2*((freq B p:ℝ)/k) by ring]
  constructor <;> linarith only [h0,h1,h2,h3,div_pos hn hk]

end Config
end Rota.Full
