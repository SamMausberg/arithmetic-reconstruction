import Arithmetic.Readers.StorageKernelRank

/-!
For a prescribed integral rank packing, the largest tight subset
omitting a chosen item specifies one subspace on which a new form
must be nonzero. At a two-user item there are just two such tests.
-/
noncomputable section
open Module
open scoped Classical
namespace ExactStorage.PolyRank

variable {E : Type*} [DecidableEq E] [Fintype E]

def Tight (r : PolyRank E) (x : E → ℕ) (s : Finset E) := (∑ e ∈ s, x e) = r s

variable {r : PolyRank E} {x : E → ℕ} {s t : Finset E}

lemma Feasible.tight_union (p : r.Feasible Finset.univ x) (hs : r.Tight x s) (ht : r.Tight x t) :
    r.Tight x (s ∪ t) := by
  have a := r.submod s t
  have b := p (s ∩ t) (Finset.subset_univ _)
  have c := p (s ∪ t) (Finset.subset_univ _)
  have d : (∑ i ∈ s ∪ t, x i) + (∑ i ∈ s ∩ t, x i) =
      (∑ i ∈ s, x i) + ∑ i ∈ t, x i := Finset.sum_union_inter
  unfold Tight at *
  omega

lemma Feasible.tight_max (p : r.Feasible Finset.univ x) (e : E) :
    ∃ t : Finset E, e ∉ t ∧ r.Tight x t ∧
      ∀ s : Finset E, e ∉ s → r.Tight x s → s ⊆ t := by
  let U := Finset.univ.filter (fun s : Finset E => e ∉ s ∧ r.Tight x s)
  have a : ∅ ∈ U := by simp [U,Tight]
  obtain ⟨t,ht,maximal⟩ := Finset.exists_max_image U Finset.card ⟨∅,a⟩
  obtain ⟨_,ne,tight⟩ := Finset.mem_filter.mp ht
  refine ⟨t,ne,tight,?_⟩
  intro s en ts
  have b : s ∪ t ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [en,ne],p.tight_union ts tight⟩
  have v : t = s ∪ t := Finset.eq_of_subset_of_card_le Finset.subset_union_right (maximal _ b)
  exact Finset.subset_union_left.trans v.ge

end ExactStorage.PolyRank

namespace ExactStorage
variable {K V E : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {G : Submodule K V} {P : E → Submodule K V}
variable [FiniteDimensional K V] [DecidableEq E] [Fintype E]

def Fillable (G : Submodule K V) (P : E → Submodule K V) (x : E → ℕ) :=
  (kRank G P).Feasible Finset.univ x

lemma Fillable.step {x : E → ℕ} {e : E}
    (p : Fillable G P (PolyRank.plusOne x e)) :
    ∃ M : Submodule K V, M ≤ G ∧ ¬M ≤ P e ∧
      ∀ f : V →ₗ[K] K, ¬M ≤ LinearMap.ker f → Fillable (G ⊓ LinearMap.ker f) P x := by
  obtain ⟨t,en,te,maximal⟩ := PolyRank.Feasible.tight_max p e
  let M := cutKer G P t
  refine ⟨M,cut_left _ _ _,?_,?_⟩
  · intro h
    have a := p (insert e t) (Finset.subset_univ _)
    rw [Finset.sum_insert en,te,rank_cut,rank_cut,cut_insert,inf_eq_left.mpr h] at a
    simp only [PolyRank.plusOne,if_true,M] at a
    omega
  · intro f nf s _
    have a := p s (Finset.subset_univ _)
    have b := one_loss G P s f
    by_cases he : e ∈ s
    · rw [PolyRank.sum_plusOne,if_pos he] at a
      omega
    · by_cases tight : (kRank G P).Tight (PolyRank.plusOne x e) s
      · have m := cut_mono G P (maximal s he tight)
        have l := no_loss (f:=f) (fun w => nf (m.trans w))
        rw [PolyRank.sum_plusOne,if_neg he] at a
        omega
      · unfold PolyRank.Tight at tight
        rw [PolyRank.sum_plusOne,if_neg he] at a tight
        omega

end ExactStorage
end
