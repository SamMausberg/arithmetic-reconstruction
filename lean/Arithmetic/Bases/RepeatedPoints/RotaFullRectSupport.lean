import Arithmetic.Bases.RepeatedPoints.RotaFullRectLists
import Arithmetic.Bases.RepeatedPoints.RotaFullRectLeaf
import Arithmetic.Bases.RepeatedPoints.RotaFullRectPlan

/-! Constructing the inputs to the route execution theorem. -/
noncomputable section
namespace Rota.Girth.Rect
open Set Matroid Pivot Route
open scoped Classical

variable {α β ι : Type*} {M : Matroid α} {c : α → ι} {p : α → β}
    {X Y Z U V B : ι → ι → α} {P Q : ι → ι → Prop} {n d b : ℕ}
    {i j k l m a r s t : ι} {S T E A C : Set ι} {H Δ : Set α} {x y z : α}
    {o : Option ι}

variable [Fintype α] [Fintype ι]

open Four in
structure Prepared (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (Good : (ι → ι → α) → Prop) (X : ι → ι → α) (Δ : Set α) (C : Set ι) (b : ℕ)
    (L : ι → Option ι → Set (ι × ι)) (R : Routes ι) : Prop where
  localFan : LocalFan C b (marked M X P Δ) L R
  free : ∀ {j o i l}, marked M X P Δ j o → (i,l) ∈ L j o → ¬ P i j
  leaf : ∀ {Y : ι → ι → α} {S T : Set ι} {j : ι} {H : Set α},
    Layout c Y → Good Y → fixes X P Y → S.ncard ≤ b/100 → j ∈ S →
    ¬ M.IsBase (col Y j) → (∀ k ∈ T, ¬ active M Y j k) →
    Aim M Y j T H → thin Δ H →
    ∃ U, Safe c P S {j} Y U ∧ Good U ∧ Win4 M Y U j T
  spend : ∀ {Y : ι → ι → α} {S T : Set ι} {j i l m m' : ι} {o : Option ι},
    marked M X P Δ j o → (i,l) ∈ L j o → m ∈ R.more j i l → m' ∈ R.last j i l m →
    Layout c Y → Good Y → fixes X P Y →
    (∀ k, Y k l = X k l) → (∀ k, Y k m = X k m) → (∀ k, Y k m' = X k m') →
    Y i j = X i j → active M Y j i →
    (∀ k ∈ T, ¬ active M Y j k) → (∀ k ∈ T, Y k j = X k j) →
    Aim M Y j T (screen M X j o) →
    ∃ Z, Step M c P Good X Y Z S T j i l m m' (R.aux j i l m)

def routes (p : α → β) (X : ι → ι → α) (C : Set ι) : Four.Routes ι :=
  ⟨fun j i l ↦ {m ∈ C | donor p X ∅ ∅ j i m ∧ donor p X ∅ ∅ l i m},
    fun _ _ _ m ↦ m,fun j _ l m ↦ C \ {j,l,m}⟩

namespace Room

variable (h : Room M c p P B Δ A C n d b)
include h

theorem support (hX : Layout c X) (hf : fixes B P X) (hc : Clean p X) :
    ∃ L R, Prepared M c P (Clean p) X Δ C b L R := by
  obtain ⟨L,hL,hdis⟩ := h.lists hX hf hc
  let R := routes p X C
  have fan : Four.Fan b (marked M X P Δ) L R := by
    refine ⟨fun j o hm ↦ (hL j o hm).1,?_,hdis,?_,?_,?_,?_,?_⟩
    · intro j o hm i l hi e
      subst l
      exact ((hL j o hm).2 i j hi).2.2.2 (in_seen _ _ _ _)
    · intro j o hm i l hi
      obtain ⟨hia,hl,_⟩ := (hL j o hm).2 i l hi
      exact (h.donors_empty hX hf hia (h.marked_mem hf hm) hl).trans
        (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4))
    · exact fun _ _ _ _ _ _ _ _ _ _ e ↦ e
    · intro j o hm i l hi m hu
      exact ⟨hu.2.1.distinct,hu.2.2.distinct⟩
    · intro j o hm i l hi m hu
      have ht : ({j,l,m} : Set ι).ncard ≤ 3 :=
        (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
          ((Set.ncard_insert_le _ _).trans (by simp)) _)
      change b ≤ 4*(C \ {j,l,m}).ncard
      have := Set.ncard_le_ncard_diff_add_ncard C {j,l,m}
      have := h.cols
      have := h.large
      omega
    · intro j o hm i l hi m hu a ha
      exact ⟨fun e ↦ ha.2 (Or.inl e),fun e ↦ ha.2 (Or.inr (Or.inl e)),
        fun e ↦ ha.2 (Or.inr (Or.inr e))⟩
  have hlocal : LocalFan C b (marked M X P Δ) L R := by
    refine ⟨fan,?_,fun _ _ _ _ hm ↦ hm.1,fun _ _ _ _ ↦ rfl,
      fun _ _ _ _ ↦ Set.diff_subset⟩
    intro j o hm i l hi
    obtain ⟨hia,hl,_⟩ := (hL j o hm).2 i l hi
    exact ⟨h.subset hia,hl⟩
  refine ⟨L,R,hlocal,?_,?_,?_⟩
  · intro j o i l hm hi
    exact (h.free i j).mpr ⟨((hL j o hm).2 i l hi).1,h.marked_mem hf hm⟩
  · intro Y S T j H hy hcl hfix
    exact h.leaf hy hcl (fixes_chain hf hfix)
  intro Y S T j i l m a o hmark hmem hmu hav hy hcl _ hl hm ha hj hi ht he hg
  obtain ⟨hia,hlC,ho,hnew⟩ := (hL j o hmark).2 i l hmem
  have hp := (h.free i j).mpr ⟨hia,h.marked_mem hf hmark⟩
  have hp' := (h.free i l).mpr ⟨hia,hlC⟩
  have hlj := fan.other j o hmark i l hmem
  obtain ⟨hmj,hml⟩ := fan.third j o hmark i l hmem m hmu
  obtain ⟨haj,hal,ham⟩ := fan.fourth j o hmark i l hmem m hmu a hav
  have ch : Choice p P X j i l m m a :=
    ⟨(h.free i m).mpr ⟨hia,hmu.1⟩,hmu.2.1.2.2.1,Or.inl hmu.2.2.2.2.2⟩
  exact h.step hX hc hy hcl hp hp' hlj hmj hml haj hal ham ch hnew
    hl hm ha hj hi ht he hg ho

end Room
end Rota.Girth.Rect
