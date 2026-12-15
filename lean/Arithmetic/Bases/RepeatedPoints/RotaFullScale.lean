import Arithmetic.Bases.RepeatedPoints.RotaFullParts
import Arithmetic.Bases.Exchanges.RotaTreeLaw
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Inequalities and counting conventions shared by the block construction. -/
-- The parameters in the size estimates use powers up to 400.
set_option exponentiation.threshold 512
noncomputable section
open scoped Classical
namespace Rota.Full
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {n d L h k m : ℕ}

namespace Params
variable (P : Params n d L h k m)
include P

lemma Llo : 1000 ≤ L := by have := P.lo; omega
lemma Lpos : 0 < L := by have := P.lo; omega
lemma Lbig : 10^130 ≤ L := by have := P.lo; omega
lemma hpos : 0 < h := lt_of_lt_of_le (by have := P.Lpos; positivity) P.hi
lemma kpos : 0 < k := by rw [← P.blocks]; have := P.Lpos; have := P.hpos; positivity
lemma hle : h ≤ k := by
  rw [← P.blocks]
  exact Nat.le_mul_of_pos_left _ (by have := P.Lpos; omega)
lemma Lh : L ≤ h := le_trans (Nat.le_self_pow (by decide : 300 ≠ 0) _) P.hi
lemma Lk : L ≤ k := P.Lh.trans P.hle
lemma kbig : 1000 ≤ k := P.Llo.trans P.Lk
lemma Lpow : L^300 ≤ k := P.hi.trans P.hle
lemma kpow : k^100 ≤ n :=
  (Nat.le_mul_of_pos_right _ P.pos).trans P.large
lemma kn : k ≤ n := le_trans (Nat.le_self_pow (by decide : 100 ≠ 0) _) P.kpow
lemma npos : 0 < n := P.kpos.trans_le P.kn
lemma nbig : 1000 ≤ n := P.kbig.trans P.kn
lemma kp {q : ℕ} (hq : q ≤ 100) : k^q ≤ n :=
  (Nat.pow_le_pow_right P.kpos hq).trans P.kpow
lemma lp {q : ℕ} (hq : q ≤ 300) : L^q ≤ k :=
  (Nat.pow_le_pow_right (show 1 ≤ L from P.Lpos) hq).trans P.Lpow
lemma clo {q : ℕ} (hq : q < 300) : 1000 * L^q ≤ k := by
  refine (Nat.mul_le_mul_right _ P.Llo).trans ?_
  rw [← pow_succ']
  exact P.lp hq
lemma cko {q : ℕ} (hq : q < 100) : 1000 * k^q ≤ n := by
  refine (Nat.mul_le_mul_right _ P.kbig).trans ?_
  rw [← pow_succ']
  exact P.kp hq

lemma rL : (1000:ℝ) ≤ L := by exact_mod_cast P.Llo
lemma rk : (1000:ℝ) ≤ k := by exact_mod_cast P.kbig
lemma rn : (1000:ℝ) ≤ n := by exact_mod_cast P.nbig
lemma rLp : (0:ℝ) < L := by exact_mod_cast P.Lpos
lemma rkp : (0:ℝ) < k := by exact_mod_cast P.kpos
lemma rhp : (0:ℝ) < h := by exact_mod_cast P.hpos
lemma rnp : (0:ℝ) < n := by exact_mod_cast P.npos
lemma rlp {q : ℕ} (hq : q ≤ 300) : (L:ℝ)^q ≤ k := by exact_mod_cast P.lp hq
lemma rkp' {q : ℕ} (hq : q ≤ 100) : (k:ℝ)^q ≤ n := by exact_mod_cast P.kp hq
lemma rblocks : 2*(L:ℝ)*h = k := by exact_mod_cast P.blocks
lemma Lr {q : ℕ} (hq : q < 300) : 1000*(L:ℝ)^q ≤ k := by exact_mod_cast P.clo hq
lemma Kr {q : ℕ} (hq : q < 100) : 1000*(k:ℝ)^q ≤ n := by exact_mod_cast P.cko hq
lemma Lcast : (10:ℝ)^130 ≤ L := by exact_mod_cast P.Lbig
lemma rL1 : (1:ℝ) ≤ L := by linarith only [P.rL]
lemma rk1 : (1:ℝ) ≤ k := by linarith only [P.rk]
lemma rn1 : (1:ℝ) ≤ n := by linarith only [P.rn]

lemma card_block : Fintype.card (Block L h) = k := by
  simp [Block, ← P.blocks, Nat.mul_comm L 2]
lemma card_block_le : Fintype.card (Block L h) ≤ n := P.card_block.le.trans P.kn
omit P in
lemma ndiv (n k : ℕ) : k * (n/k) ≤ n := Nat.mul_div_le _ _
lemma floor : n ≤ 2*k * (n/k) := by
  have hh := Nat.mod_add_div n k
  have hl := Nat.mod_lt n P.kpos
  have hz := P.cko (q:=1) (by decide)
  rw [pow_one] at hz
  rw [mul_assoc]
  omega
lemma size_le {s : ℕ} (hs : s ≤ n/k+1) : k*s ≤ 2*n := by
  have h := Nat.mul_le_mul_left k hs
  rw [Nat.mul_add, Nat.mul_one] at h
  have := ndiv n k
  have := P.kn
  omega

lemma width_r {s : ℕ} (hs : n/k ≤ s ∧ s ≤ n/k+1) :
    |(s:ℝ) - (n:ℝ)/k| ≤ 1 := by
  have lo := Nat.mul_le_mul_left k hs.1
  have hi := Nat.mul_le_mul_left k hs.2
  rw [Nat.mul_add, Nat.mul_one] at hi
  have h0 := Nat.mod_add_div n k
  have h1 := Nat.mod_lt n P.kpos
  have hlo : (n:ℝ) ≤ ((s:ℝ) + 1)*k := by
    exact_mod_cast (show n ≤ (s+1)*k by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm s k]; omega)
  have hhi : ((s:ℝ) - 1)*k ≤ n := by
    have hh : (s:ℝ)*k ≤ (n:ℝ)+k := by
      exact_mod_cast (show s*k ≤ n+k by rw [Nat.mul_comm s k]; omega)
    linarith
  have hA := (div_le_iff₀ P.rkp).mpr hlo
  have hB := (le_div_iff₀ P.rkp).mpr hhi
  exact abs_le.mpr ⟨by linarith only [hA],by linarith only [hB]⟩

end Params

lemma bit_sum {α : Type*} [Fintype α] (X : Set α) (P : α → Prop) :
    (∑ x ∈ X.toFinset, bit (P x)) = ({x ∈ X | P x}.ncard:ℝ) := by
  simp [bit, Set.ncard_eq_toFinset_card']
  congr 1
  ext x
  simp

lemma real_size (X : Set β) :
    (∑ _ ∈ X.toFinset, (1:ℝ)) = X.ncard := by simp [Set.ncard_eq_toFinset_card']

/-- Slot labels are repeated identically across regions. -/
abbrev Slot (h : ℕ) := Bool × Fin h

def slot (s : Block L h) : Slot h := (s.1.2,s.2)
def blockAt (r : Fin L) (z : Slot h) : Block L h := ((r,z.1),z.2)

@[simp] lemma slot_of (r : Fin L) (z : Slot h) : slot (blockAt r z) = z := rfl
@[simp] lemma at_of (s : Block L h) : blockAt s.1.1 (slot s) = s := rfl
@[simp] lemma card_slot (h : ℕ) : Fintype.card (Slot h) = 2*h := by simp [Slot]

def splitBlock (L h : ℕ) : Block L h ≃ Fin L × Slot h where
  toFun s := (s.1.1, slot s)
  invFun t := blockAt t.1 t.2
  left_inv _ := rfl
  right_inv _ := rfl

lemma sum_slots {α : Type*} [AddCommMonoid α] (f : Block L h → α) :
    ∑ s, f s = ∑ r : Fin L, ∑ z : Slot h, f (blockAt r z) := by
  rw [← Fintype.sum_prod_type' (fun r z ↦ f (blockAt r z))]
  exact Fintype.sum_equiv (splitBlock L h) _ _ fun _ => rfl

lemma sum_one_region {α : Type*} [AddCommMonoid α] (f : Slot h → α) (r : Fin L) :
    ∑ s : Block L h, (if s.1.1 = r then f (slot s) else 0) = ∑ z, f z := by
  rw [sum_slots]
  simp [blockAt, slot, Finset.sum_ite_irrel]

end Rota.Full
