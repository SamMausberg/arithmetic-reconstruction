import Arithmetic.Bases.RepeatedPoints.RotaFullCounts
import Arithmetic.Bases.RepeatedPoints.RotaFullSlots

/-! Randomising the free slots of each ordinary point. -/
-- The parameters in the size estimates use powers up to 400.
set_option exponentiation.threshold 512
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth Equiv

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

abbrev Shuffle (β : Type*) (h : ℕ) := β → Perm (Slot h)

def effective (B : ι → Set β) (n L : ℕ) (p : β) : ℕ :=
  if p ∈ ultra B n L then 1 else freq B p

namespace Config

variable (X : Config M B n d L h k m)

include X in
lemma rate_bound (p : β) : 8*L*effective B n L p+n ≤ 8*L*n := by
  rw [effective]
  split
  · have hn := X.par.nbig
    have hl := X.par.Llo
    nlinarith
  rename_i h
  exact le_of_not_gt (fun hx ↦ h hx)

include X in
lemma rate_pos (p : β) : 0 < effective B n L p := by
  rw [effective]
  split
  · decide
  exact X.input.support p

def port (p : β) : Port n L h k (effective B n L p) :=
  Classical.choice (Port.exists_port X.par (X.rate_pos p) (X.rate_bound p))

private theorem freeSet_exists (p : β) :
    ∃ S : Set (Slot h), S.ncard = 2*h-(X.port p).q := by
  obtain ⟨s,_,he⟩ := Finset.exists_subset_card_eq
    (show 2*h-(X.port p).q ≤ (Finset.univ : Finset (Slot h)).card by simp)
  exact ⟨s, by simpa using he⟩

def freeSet (p : β) : Set (Slot h) := (X.freeSet_exists p).choose

lemma free_size (p : β) : (X.freeSet p).ncard = 2*h-(X.port p).q :=
  (X.freeSet_exists p).choose_spec

lemma free_many (p : β) : 2*h ≤ 8*L*(X.freeSet p).ncard := by
  rw [free_size]
  exact (X.port p).many

lemma free_two (p : β) : 2 ≤ (X.freeSet p).ncard := by
  have h0 := X.free_many p
  have h1 : 8*L < 2*h := by
    have hh : L^2 ≤ h :=
      (Nat.pow_le_pow_right X.par.Lpos (by decide : 2 ≤ 300)).trans X.par.hi
    have := X.par.Llo
    nlinarith only [hh,this]
  by_contra! hc
  have := Nat.mul_le_mul_left (8*L) (show (X.freeSet p).ncard ≤ 1 by omega)
  omega

def menu (g : Shuffle β h) (p : β) : Set (Slot h) := {z | g p z ∈ X.freeSet p}

lemma menu_size (g : Shuffle β h) (p : β) : (X.menu g p).ncard = (X.freeSet p).ncard :=
  card_set_perm (X.freeSet p) (g p)

lemma menu_few (g : Shuffle β h) (p : β) : ((X.menu g p)ᶜ).ncard = (X.port p).q := by
  have h := ncard_add_ncard_compl (X.menu g p)
  rw [Nat.card_eq_fintype_card,card_slot,menu_size,free_size] at h
  have := (X.port p).qle
  omega

lemma no_fixed {p : β} (hp : p ∉ heavy B n k) : (X.port p).q = 0 := by
  apply (X.port p).small
  have hl : effective B n L p ≤ freq B p := by
    unfold effective
    split
    · exact X.input.support p
    exact le_rfl
  exact (Nat.mul_le_mul_left _ hl).trans_lt (lt_of_not_ge hp)

lemma menu_all (g : Shuffle β h) (p : β) (hp : p ∉ heavy B n k) :
    X.menu g p = univ := by
  refine Set.eq_of_subset_of_ncard_le (subset_univ _) ?_
  simp [menu_size,free_size,X.no_fixed hp,Nat.card_eq_fintype_card]

def price (p : β) (z : Slot h) (σ : Perm (Slot h)) : ℝ :=
  if σ z ∈ X.freeSet p then (X.port p).y else (X.port p).x

lemma price_bound (p : β) (z : Slot h) (σ : Perm (Slot h)) :
    1 / ((k:ℝ)*L^3) ≤ X.price p z σ ∧ X.price p z σ ≤ (L:ℝ)^6/k := by
  unfold price
  split
  · exact ⟨(X.port p).lowy,(X.port p).hiy⟩
  exact ⟨(X.port p).lowx,(X.port p).hix⟩

lemma price_range (p : β) (z : Slot h) (σ : Perm (Slot h)) :
    0 ≤ X.price p z σ ∧ X.price p z σ ≤ 1 := by
  obtain ⟨hl,hu⟩ := X.price_bound p z σ
  exact ⟨le_trans (by positivity) hl,hu.trans ((div_le_one X.par.rkp).mpr
    (X.par.rlp (by decide)))⟩

lemma price_sum (p : β) (g : Shuffle β h) :
    ∑ z : Slot h, X.price p z (g p) = 1 / (L:ℝ) := by
  have hv (z : Slot h) : X.price p z (g p) =
      bit (z ∈ X.menu g p) * (X.port p).y +
      bit (z ∈ (X.menu g p)ᶜ) * (X.port p).x := by
    by_cases hz : g p z ∈ X.freeSet p <;> simp [price,menu,hz]
  simp_rw [hv]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, sum_bit_set,
    sum_bit_set,menu_few,menu_size,free_size,eq_div_iff X.par.rLp.ne']
  rw [mul_comm,add_comm]
  exact (X.port p).total

section
local instance (priority:=high) slotDec (h : ℕ) : DecidableEq (Slot h) :=
  fun _ _ => Classical.propDecidable _

lemma price_mean (p : β) (z t : Slot h) :
    (Permute.law (Slot h)).avg (X.price p z) =
      (Permute.law (Slot h)).avg (X.price p t) := by
  have hs (σ : Perm (Slot h)) : X.price p z (Permute.switch z t σ) = X.price p t σ := by
    simp [price,Permute.switch]
  unfold Permute.law Law.avg
  rw [← Equiv.sum_comp (Permute.switch z t) (fun σ ↦
    (Law.uniform (Perm (Slot h))).mass σ * X.price p z σ)]
  simp only [Law.uniform, hs]

lemma pair_prob (p : β) (z u : Slot h) :
    1 / (128*(L:ℝ)^2) ≤ (Permute.law (Slot h)).prob
      (fun σ ↦ σ z ∈ X.freeSet p ∧ σ u ∈ X.freeSet p) := by
  letI : Nonempty (Slot h) := Fintype.card_pos_iff.mp (by rw [card_slot]; have := X.par.hpos; omega)
  refine le_trans ?_ (Permute.two_hit (X.freeSet p) z u)
  have hf : (2:ℝ) ≤ (X.freeSet p).ncard := by exact_mod_cast X.free_two p
  have hm : (Fintype.card (Slot h):ℝ) ≤ 8*L*((X.freeSet p).ncard:ℝ) := by
    rw [card_slot]
    exact_mod_cast X.free_many p
  have hL := X.par.rLp
  have h1 : 1/(8*(L:ℝ)) ≤ ((X.freeSet p).ncard:ℝ)/Fintype.card (Slot h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hm]
  have h2 : 1/(16*(L:ℝ)) ≤ (((X.freeSet p).ncard:ℝ)-1)/Fintype.card (Slot h) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hm,mul_le_mul_of_nonneg_left hf hL.le]
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul h1 h2 (by positivity) (by positivity))
  field_simp
  linarith only

end
end Config

end Rota.Full
