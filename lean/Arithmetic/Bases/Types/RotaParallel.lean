import Arithmetic.Bases.Arrays.RotaWeak
import Arithmetic.Bases.Types.RotaRareRows

/-! Rota for few parallel classes and transport of frequency conditions. -/
noncomputable section
namespace Rota
open Matroid Set
open scoped Classical
variable {β γ ι : Type*} {M : Matroid β} {N : Matroid γ} {B : ι → Set β}
  {p : β → γ} {n : ℕ}

def symbol (M : Matroid β) (x : β) := M.closure {x}

section Representatives
variable [Nonempty β]

def representative (M : Matroid β) (C : Set β) : β :=
  if h : ∃ y ∈ M.E, symbol M y = C then Classical.choose h else Classical.arbitrary _

def reduce (M : Matroid β) (x : β) := representative M (symbol M x)

lemma reduction (M : Matroid β) {x : β} (hx : x ∈ M.E) :
    reduce M x ∈ M.E ∧ symbol M (reduce M x) = symbol M x := by
  unfold reduce representative
  have h : ∃ y ∈ M.E, symbol M y = symbol M x := ⟨x,hx,rfl⟩
  rw [dif_pos h]
  exact Classical.choose_spec h

lemma reduce_rank {A : Set β} (ha : A ⊆ M.E) :
    M.eRk (reduce M '' A) = M.eRk A := by
  have he : M.closure (reduce M '' A) = M.closure A := by
    apply Set.Subset.antisymm <;> apply M.closure_subset_closure_of_subset_closure
    · rintro _ ⟨x,hx,rfl⟩
      have hx' := reduction M (ha hx)
      apply M.closure_mono (Set.singleton_subset_iff.mpr hx)
      change reduce M x ∈ symbol M x
      rw [← hx'.2]
      exact M.mem_closure_of_mem (mem_singleton _) (singleton_subset_iff.mpr hx'.1)
    intro x hx
    have hx' := reduction M (ha hx)
    apply M.closure_mono (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem (reduce M) hx))
    change x ∈ symbol M (reduce M x)
    rw [hx'.2]
    exact M.mem_closure_of_mem (mem_singleton _) (singleton_subset_iff.mpr (ha hx))
  rw [← M.eRk_closure_eq,he,M.eRk_closure_eq]

lemma reduce_base (hr : M.eRank = n) {A : Set β} (ha : M.IsBase A) :
    M.IsBase (reduce M '' A) := by
  refine base_of_full hr ?_ ((Set.encard_image_le _ _).trans ha.encard_eq_eRank.le)
  rw [reduce_rank ha.subset_ground,ha.indep.eRk_eq_encard,ha.encard_eq_eRank]

theorem of_parallel_reduction (hr : M.eRank = n) (hb : ∀ i, M.IsBase (B i))
    (h : Rearrangement M (mapRows (reduce M) B)) : Rearrangement M B := by
  apply pullback hr hr hb (fun i => reduce_base hr (hb i)) _ h
  intro A ha
  exact (reduce_rank (ha.trans (Set.iUnion_subset fun i => (hb i).subset_ground))).le

lemma reduce_eq {x y : β} (hx : x ∈ M.E) (hy : y ∈ M.E) :
    reduce M x = reduce M y ↔ symbol M x = symbol M y := by
  constructor
  · intro h
    rw [← (reduction M hx).2,← (reduction M hy).2,h]
  intro h
  exact congrArg (representative M) h

end Representatives

theorem few_classes [Fintype ι] (M : Matroid β) (B : ι → Set β)
    (hb : ∀ i, M.IsBase (B i)) (n : ℕ) (hι : Fintype.card ι = n) (hr : M.eRank = n)
    (hm : 10^18 * (symbol M '' (⋃ i, B i)).ncard ≤ (10^18+1)*n) :
    Rearrangement M B := by
  cases isEmpty_or_nonempty β with
  | inl he =>
    apply small_support M B hb n hι hr
    have hem : (⋃ i, B i) = ∅ := by ext x; exact isEmptyElim x
    simp [hem]
  | inr he =>
    apply of_parallel_reduction hr hb
    apply small_support M _ (fun i => reduce_base hr (hb i)) n hι hr
    have hf := Set.finite_iUnion
      (fun i => Set.finite_of_encard_eq_coe ((hb i).encard_eq_eRank.trans hr))
    have heq : (⋃ i, reduce M '' B i) =
        representative M '' (symbol M '' (⋃ i, B i)) := by
      rw [image_image, image_iUnion]
      rfl
    rw [heq]
    exact (Nat.mul_le_mul_left _ (Set.ncard_image_le (hf.image (symbol M)))).trans hm

end Rota
