import Arithmetic.Readers.StorageSelect

/-!
Componentwise construction of a joint bank.
Each bound is stable when extra forms are adjoined.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def CanStore (n : ℝ) (P : Bank K V → Prop) : Prop :=
  ∃ S : Bank K V, (S.card : ℝ) ≤ n ∧ ∀ T : Bank K V, S ⊆ T → P T

namespace CanStore
variable {n m : ℝ} {P Q : Bank K V → Prop}

lemma add (p : CanStore n P) (q : CanStore m Q) :
    CanStore (n + m) (fun S => P S ∧ Q S) := by
  obtain ⟨S,hS,cS⟩ := p
  obtain ⟨T,hT,cT⟩ := q
  refine ⟨S ∪ T,?_,?_⟩
  · have h : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by
      exact_mod_cast Finset.card_union_le S T
    exact h.trans (add_le_add hS hT)
  · intro U hu
    exact ⟨cS U (Finset.subset_union_left.trans hu),cT U (Finset.subset_union_right.trans hu)⟩

lemma rearrange (p : CanStore n P) (cost : n ≤ m)
    (refine : ∀ S, P S → Q S) : CanStore m Q := by
  obtain ⟨S,hS,cS⟩ := p
  exact ⟨S,hS.trans cost,fun T h => refine T (cS T h)⟩

lemma attain (p : CanStore n P) : ∃ S : Bank K V, (S.card : ℝ) ≤ n ∧ P S := by
  obtain ⟨S,hS,cS⟩ := p
  exact ⟨S,hS,cS S (by rfl)⟩

variable [FiniteDimensional K V] {G L : Submodule K V}

lemma step (h : L ≤ G) : CanStore (rd G - rd L) (fun S => Detect S G L) := by
  obtain ⟨S,hS,dS⟩ := exists_bank h
  exact ⟨S,hS,fun T => dS.mono⟩

end CanStore

lemma rd_top (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :
    rd (⊤ : Submodule K V) = dimV K V := by
  unfold rd dimV
  rw [finrank_top]

end ExactStorage
end
