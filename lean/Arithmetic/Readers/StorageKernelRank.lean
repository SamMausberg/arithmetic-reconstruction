import Arithmetic.Readers.StoragePolyIntersection
import Arithmetic.Readers.StorageLPBank

/-!
The integer rank induced by a family of common kernels, restricted to
a current source subspace G. The kernel left on a sublist is its
intersection inside G.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage

variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]

def cutKer (G : Submodule K V) (P : E → Submodule K V) (s : Finset E) : Submodule K V :=
  G ⊓ ⨅ e ∈ s, P e

lemma le_cutKer {G X : Submodule K V} {P : E → Submodule K V} {s : Finset E} :
    X ≤ cutKer G P s ↔ X ≤ G ∧ ∀ e ∈ s, X ≤ P e := by
  simp only [cutKer,le_inf_iff,le_iInf_iff]

lemma cut_left (G : Submodule K V) (P : E → Submodule K V) (s : Finset E) :
    cutKer G P s ≤ G := inf_le_left

lemma cut_one (G : Submodule K V) (P : E → Submodule K V) {s : Finset E} {e : E} (h : e ∈ s) :
    cutKer G P s ≤ P e := (le_cutKer.mp le_rfl).2 e h

lemma cut_empty (G : Submodule K V) (P : E → Submodule K V) : cutKer G P ∅ = G := by
  apply le_antisymm (cut_left _ _ _)
  exact le_cutKer.mpr ⟨le_rfl, by simp⟩

lemma cut_mono (G : Submodule K V) (P : E → Submodule K V) {s t : Finset E} (h : s ⊆ t) :
    cutKer G P t ≤ cutKer G P s :=
  le_cutKer.mpr ⟨cut_left _ _ _,fun _ he => cut_one _ _ (h he)⟩

lemma cut_restrict (G X : Submodule K V) (P : E → Submodule K V) (s : Finset E) :
    cutKer (G ⊓ X) P s = cutKer G P s ⊓ X := by
  unfold cutKer
  rw [inf_right_comm]

variable [DecidableEq E]

lemma cut_union (G : Submodule K V) (P : E → Submodule K V) (s t : Finset E) :
    cutKer G P (s ∪ t) = cutKer G P s ⊓ cutKer G P t := by
  refine le_antisymm
    (le_inf (cut_mono _ _ Finset.subset_union_left) (cut_mono _ _ Finset.subset_union_right))
    (le_cutKer.mpr ⟨inf_le_left.trans (cut_left _ _ _),?_⟩)
  intro e he
  rcases Finset.mem_union.mp he with hs|ht
  · exact inf_le_left.trans (cut_one _ _ hs)
  · exact inf_le_right.trans (cut_one _ _ ht)

lemma cut_insert (G : Submodule K V) (P : E → Submodule K V) (s : Finset E) (e : E) :
    cutKer G P (insert e s) = cutKer G P s ⊓ P e := by
  refine le_antisymm (le_inf (cut_mono _ _ (Finset.subset_insert _ _))
    (cut_one _ _ (Finset.mem_insert_self _ _)))
    (le_cutKer.mpr ⟨inf_le_left.trans (cut_left _ _ _),?_⟩)
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hs
  · exact inf_le_right
  · exact inf_le_left.trans (cut_one _ _ hs)

variable [FiniteDimensional K V]

def kRank (G : Submodule K V) (P : E → Submodule K V) : PolyRank E where
  val s := finrank K G - finrank K (cutKer G P s)
  zero := by rw [cut_empty,Nat.sub_self]
  mono := fun h => Nat.sub_le_sub_left (Submodule.finrank_mono (cut_mono G P h)) _
  submod s t := by
    have a := Submodule.finrank_mono (cut_left G P s)
    have b := Submodule.finrank_mono (cut_left G P t)
    have c := Submodule.finrank_mono (cut_left G P (s ∩ t))
    have d := Submodule.finrank_mono (cut_left G P (s ∪ t))
    have u := Submodule.finrank_sup_add_finrank_inf_eq (cutKer G P s) (cutKer G P t)
    have p := Submodule.finrank_mono
      (sup_le (cut_mono G P (Finset.inter_subset_left (s₁:=s) (s₂:=t)))
        (cut_mono G P Finset.inter_subset_right))
    rw [cut_union] at d ⊢
    omega

lemma rank_cut (G : Submodule K V) (P : E → Submodule K V) (s : Finset E) :
    kRank G P s = finrank K G - finrank K (cutKer G P s) := rfl

lemma rd_cut (G : Submodule K V) (P : E → Submodule K V) (s : Finset E) :
    ((kRank G P s : ℕ) : ℝ) = rd G - rd (cutKer G P s) := by
  rw [rank_cut,Nat.cast_sub (Submodule.finrank_mono (cut_left _ _ _))]
  rfl

lemma one_loss (G : Submodule K V) (P : E → Submodule K V)
    (s : Finset E) (f : V →ₗ[K] K) :
    kRank G P s ≤ kRank (G ⊓ LinearMap.ker f) P s + 1 := by
  have p : finrank K G ≤ finrank K ↥(G ⊓ LinearMap.ker f) + 1 := by
    have z := one_form_bound f G
    unfold rd at z
    exact_mod_cast z
  have m : finrank K ↥(cutKer G P s ⊓ LinearMap.ker f) ≤ finrank K (cutKer G P s) :=
    Submodule.finrank_mono inf_le_left
  rw [rank_cut,rank_cut,cut_restrict]
  omega

lemma no_loss {G : Submodule K V} {P : E → Submodule K V}
    {s : Finset E} {f : V →ₗ[K] K} (h : ¬cutKer G P s ≤ LinearMap.ker f) :
    kRank G P s ≤ kRank (G ⊓ LinearMap.ker f) P s := by
  have p : finrank K G ≤ finrank K ↥(G ⊓ LinearMap.ker f) + 1 := by
    have z := one_form_bound f G
    unfold rd at z
    exact_mod_cast z
  have m : finrank K ↥(cutKer G P s ⊓ LinearMap.ker f) < finrank K (cutKer G P s) :=
    Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge inf_le_left (fun i => h (i.trans inf_le_right)))
  rw [rank_cut,rank_cut,cut_restrict]
  omega

end ExactStorage
end
