import Arithmetic.Bases.Paving.DeltaPave

/-! Disjoint known rows. Every placement by row permutations is proper. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} {n : ℕ} {R : Rank α} {B : ι → Set α} {A A' : ι → Fin n → α}
    {i r : ι} {j l : Fin n} {x : α}

def Apart (B : ι → Set α) : Prop := Pairwise fun i r ↦ Disjoint (B i) (B r)

namespace Apart
variable (D : Apart B)
include D

lemma preimage {β : Type*} (f : β → α) : Apart (fun i ↦ f ⁻¹' B i) :=
  fun _ _ h ↦ Disjoint.preimage _ (D h)

lemma same (hi : x ∈ B i) (hr : x ∈ B r) : i = r := by
  by_contra h
  exact disjoint_left.mp (D h) hi hr

lemma proper (h : ∀ i, BijOn (A i) univ (B i)) : Proper B A := by
  refine ⟨h,?_⟩
  intro j i r he
  change A i j = A r j at he
  exact D.same ((h i).mapsTo (mem_univ j)) (he.symm ▸ (h r).mapsTo (mem_univ j))

lemma locate (hA : Proper B A) (h : A i j ∈ column A l) : j = l := by
  obtain ⟨r,hr⟩ := h
  obtain rfl := D.same (hA.mem i j) (show A i j ∈ B r from hr ▸ hA.mem r l)
  exact (hA.inj _) hr.symm

lemma separate (hA : Proper B A) (hx : x ∈ column A j) (hx' : x ∈ column A l) : j = l := by
  obtain ⟨i,rfl⟩ := hx
  exact D.locate hA hx'

lemma diff (hA : Proper B A) (hne : j ≠ l) : Disjoint (column A j) (column A l) :=
  disjoint_left.mpr fun _ hx hx' ↦ hne (D.separate hA hx hx')

lemma outside [Fintype ι] (h : 2 ≤ Fintype.card ι) (x : α) : ∃ i, x ∉ B i := by
  obtain ⟨i,_,r,_,hir⟩ := two_members
    (show 2 ≤ (univ : Set ι).ncard by rw [ncard_univ,Nat.card_eq_fintype_card]; exact h)
  by_contra! hn
  exact hir (D.same (hn i) (hn r))

lemma perm [Fintype ι] [Fintype α] (X : Input R B n) : ∃ A : ι → Fin n → α, Proper B A := by
  have hc (i : ι) : Fintype.card (Fin n) = Fintype.card (B i) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,X.size]
  let e (i : ι) := Fintype.equivOfCardEq (hc i)
  refine ⟨fun i j ↦ (e i j).val,D.proper (fun i ↦ ?_)⟩
  exact ⟨fun _ _ ↦ Subtype.property _,fun _ _ _ _ h ↦ (e i).injective (Subtype.ext h),
    fun x hx ↦ ⟨(e i).symm ⟨x,hx⟩,mem_univ _,congrArg Subtype.val ((e i).apply_symm_apply _)⟩⟩

end Apart

/-- Rowwise permutation of the columns. -/
def shuffle (A : ι → Fin n → α) (p : ι → Equiv.Perm (Fin n)) (i : ι) :=
  A i ∘ p i

lemma Apart.shuffle (D : Apart B) (hA : Proper B A) (p : ι → Equiv.Perm (Fin n)) :
    Proper B (Pave.shuffle A p) :=
  D.proper fun i ↦ (hA.row i).comp
    ⟨fun _ _ ↦ mem_univ _,(p i).injective.injOn,
      fun j _ ↦ ⟨(p i).symm j,mem_univ _,(p i).apply_symm_apply j⟩⟩

lemma shuffle_injective (hA : Proper B A) : Injective (shuffle A) := by
  intro p q h
  funext i
  apply Equiv.ext
  intro j
  exact hA.inj i (congrFun (congrFun h i) j)

lemma fixed_column {p : ι → Equiv.Perm (Fin n)} (A : ι → Fin n → α)
    (h : ∀ i, p i j = j) : column (shuffle A p) j = column A j := by
  exact congrArg range (funext fun i ↦ congrArg (A i) (h i))

end Rota.Delta.Pave
