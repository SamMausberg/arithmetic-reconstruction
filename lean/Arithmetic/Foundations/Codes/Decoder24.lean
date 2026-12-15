import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# When a decoder of a parity can be chosen additive

Paper LF, §5. Split the columns into three disjoint lists. The middle
list must span modulo doubles. For the two outside lists it suffices
that their doubled columns span the doubles. The decoder itself is an
arbitrary function, required to be correct only on Boolean inputs.
-/

namespace Decoder24

open Function
noncomputable section

abbrev Bits (ι : Type) := ι → ZMod 2

variable {H : Type} [AddCommGroup H]
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

/-- The common sums for one list of columns. -/
def readBits (u : I → H) (x : Bits I) : H :=
  ∑ i, if x i = 0 then 0 else u i

@[simp] theorem readBits_zero (u : I → H) : readBits u 0 = 0 := by
  simp [readBits]

private theorem bitCases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  revert b
  decide

private theorem bitDouble (b : ZMod 2) : b + b = 0 := by
  revert b
  decide

/-- Complementing bits exchanges the two parts of a signed sum. -/
theorem readBits_complement (u : I → H) (x : Bits I) :
    readBits u (1 + x) + readBits u x = readBits u 1 := by
  unfold readBits
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases bitCases (x i) with h | h <;> simp [h, bitDouble]

def doubles (H : Type) [AddCommGroup H] : AddSubgroup H :=
  (show H →+ H from
    { toFun := fun x => x + x
      map_zero' := zero_add _
      map_add' := by intro x y; abel }).range

def residue : H →+ H ⧸ doubles H := QuotientAddGroup.mk' (doubles H)

theorem residue_zero_iff (h : H) :
    residue h = 0 ↔ ∃ x : H, x + x = h :=
  QuotientAddGroup.eq_zero_iff _

/-- Carries disappear in the quotient by doubles. -/
def readResidue (u : I → H) : Bits I →+ H ⧸ doubles H where
  toFun x := residue (readBits u x)
  map_zero' := by simp
  map_add' := by
    intro x y
    simp only [readBits, map_sum, ← Finset.sum_add_distrib, Pi.add_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : residue (u i) + residue (u i) = 0 := by
      rw [← map_add, residue_zero_iff]
      exact ⟨_, rfl⟩
    rcases bitCases (x i) with hx | hx <;>
      rcases bitCases (y i) with hy | hy <;> simp [hx, hy, bitDouble, h]

/-- This is span in the elementary abelian group of doubles. -/
def spansDoubles (u : I → H) : Prop :=
  ∀ h : H, ∃ x : Bits I, readBits u x + readBits u x = h + h

/-- Include the entire first list. If the residue vanishes, changing
signs in that list supplies the missing double. -/
private theorem parity_of_full_list
    {u : I → H} {v : J → H} {w : K → H}
    {a : Bits I →+ ZMod 2} {b : Bits J →+ ZMod 2} {c : Bits K →+ ZMod 2}
    {D : H → ZMod 2} (hu : spansDoubles u)
    (dec : ∀ x y z, D (readBits u x + readBits v y + readBits w z) = a x + b y + c z)
    (y : Bits J) (z : Bits K)
    (h : readResidue u 1 + readResidue v y + readResidue w z = 0) :
    a 1 + b y + c z = 0 := by
  change residue _ + residue _ + residue _ = 0 at h
  rw [← map_add, ← map_add, residue_zero_iff] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨x, hx⟩ := hu t
  have heq : readBits u (1 + x) + readBits v y + readBits w z = readBits u x := by
    apply add_right_cancel (b := readBits u x)
    calc
      _ = (readBits u (1 + x) + readBits u x) + readBits v y + readBits w z := by abel
      _ = _ := by rw [readBits_complement, hx, ht]
  have eq := dec (1 + x) y z
  rw [heq, map_add] at eq
  have base := dec x 0 0
  simp only [readBits_zero, map_zero, add_zero] at base
  apply add_right_cancel (b := a x)
  calc
    _ = a 1 + a x + b y + c z := by abel
    _ = _ := by rw [← eq, base, zero_add]

/-- The offset can be nonzero. A single affine fibre tests the kernel. -/
private theorem factor_middle {U V L : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup L] (q : U →+ V) (hq : Surjective q) (b : U →+ L) (x : V) (d : L)
    (h : ∀ y, x + q y = 0 → d + b y = 0) :
    ∃ χ : V →+ L, ∀ y, χ (q y) = b y := by
  obtain ⟨y, hy⟩ := hq (-x)
  have ker : q.ker ≤ b.ker := by
    intro z hz
    rw [AddMonoidHom.mem_ker] at hz ⊢
    have h₀ := h y (by simp [hy])
    have h₁ := h (y + z) (by simp [hy, hz])
    rwa [map_add, ← add_assoc, h₀, zero_add] at h₁
  obtain ⟨g, hg⟩ := hq.hasRightInverse
  exact ⟨q.liftOfRightInverse g hg ⟨b, ker⟩,
    q.liftOfRightInverse_comp_apply g hg ⟨b, ker⟩⟩

private theorem factor_last {U V W L : Type} [AddCommGroup U] [AddCommGroup V]
    [AddCommGroup W] [AddCommGroup L] (q : U →+ V) (hq : Surjective q)
    (r : W →+ V) (c : W →+ L) (χ : V →+ L) (x : V) (d : L)
    (h : ∀ y z, x + q y + r z = 0 → d + χ (q y) + c z = 0) :
    ∀ z, χ (r z) = c z := by
  have hd : d = χ x := by
    obtain ⟨y, hy⟩ := hq (-x)
    have hh := h y 0 (by simp [hy])
    simpa [hy, ← sub_eq_add_neg, sub_eq_zero] using hh
  intro z
  obtain ⟨y, hy⟩ := hq (-x - r z)
  have eq : x + q y + r z = 0 := by rw [hy]; abel
  have h₁ := h y z eq
  rw [hd] at h₁
  have h₂ := congrArg χ eq
  rw [map_add, map_add, map_zero] at h₂
  exact add_left_cancel (h₂.trans h₁.symm)

/-- A Boolean parity has an arbitrary decoder from the common sums
if and only if one additive character gives it on all three lists. -/
theorem decoder_iff_character
    {u : I → H} {v : J → H} {w : K → H}
    (hu : spansDoubles u) (hv : Surjective (readResidue v)) (hw : spansDoubles w)
    (a : Bits I →+ ZMod 2) (b : Bits J →+ ZMod 2) (c : Bits K →+ ZMod 2) :
    (∃ D : H → ZMod 2, ∀ x y z,
      D (readBits u x + readBits v y + readBits w z) = a x + b y + c z) ↔
    ∃ χ : H →+ ZMod 2, (∀ x, χ (readBits u x) = a x) ∧
      (∀ y, χ (readBits v y) = b y) ∧ (∀ z, χ (readBits w z) = c z) := by
  constructor
  · rintro ⟨D, dec⟩
    have left := parity_of_full_list hu dec
    have rev : ∀ z y x, D (readBits w z + readBits v y + readBits u x) =
        c z + b y + a x := by
      intro z y x
      rw [add_comm, add_comm (readBits w z), ← add_assoc, dec]
      abel
    have right := parity_of_full_list hw rev
    obtain ⟨χ, hχ⟩ := factor_middle _ hv b (readResidue u 1) (a 1) (by
      intro y h
      simpa using left y 0 (by simpa using h))
    refine ⟨χ.comp residue, ?_, hχ, ?_⟩
    · exact factor_last _ hv (readResidue u) a χ (readResidue w 1) (c 1) (by
        intro y x h
        rw [hχ]
        exact right y x h)
    · exact factor_last _ hv (readResidue w) c χ (readResidue u 1) (a 1) (by
        intro y z h
        rw [hχ]
        exact left y z h)
  · rintro ⟨χ, ha, hb, hc⟩
    exact ⟨χ, fun x y z => by rw [map_add, map_add, ha, hb, hc]⟩

end
end Decoder24
