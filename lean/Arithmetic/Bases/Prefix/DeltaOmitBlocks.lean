import Arithmetic.Bases.Paving.DeltaPaveBasics

/-!
# Tight blocks for the intersection criterion

Two different maximal tight blocks have disjoint index sets. The union of
their cores has at least one more point than the number of columns.
-/
noncomputable section
open scoped Classical
open Set Function Rota.Delta.Pave
namespace Rota.Delta.Omit

variable {α : Type*} {n : ℕ} {V V' : Fin n → Set α}
    {I P Q J : Set (Fin n)} {j l k : Fin n} {S T F G : Set α} {x y : α}

def core (V : Fin n → Set α) (P : Set (Fin n)) := {x | ∀ j ∈ P, x ∈ V j}

def Normal (V : Fin n → Set α) : Prop := ∀ j, (V j).Finite ∧ (V j).ncard + 1 = n

def Good (V : Fin n → Set α) (I : Set (Fin n)) : Prop :=
  ∀ J ⊆ I, J.Nonempty → (core V J).ncard + J.ncard ≤ n

def Tight (V : Fin n → Set α) (I P : Set (Fin n)) : Prop :=
  P ⊆ I ∧ P.Nonempty ∧ (core V P).ncard + P.ncard = n

def Block (V : Fin n → Set α) (I P : Set (Fin n)) : Prop :=
  Maximal (Tight V I) P

lemma core_sub (hj : j ∈ J) : core V J ⊆ V j := fun _ h ↦ h _ hj

lemma core_anti (h : J ⊆ P) : core V P ⊆ core V J := fun _ hx i hi ↦ hx i (h hi)

lemma core_singleton (V : Fin n → Set α) (j : Fin n) : core V {j} = V j := by
  ext; simp [core]

lemma core_union (V : Fin n → Set α) (P Q : Set (Fin n)) :
    core V (P ∪ Q) = core V P ∩ core V Q := by
  refine Subset.antisymm (subset_inter (core_anti subset_union_left)
    (core_anti subset_union_right)) ?_
  rintro x ⟨h,h'⟩ j (hj|hj)
  · exact h j hj
  exact h' j hj

lemma Normal.finite (hv : Normal V) (hj : J.Nonempty) : (core V J).Finite := by
  obtain ⟨j,hj⟩ := hj
  exact (hv j).1.subset (core_sub hj)

lemma Normal.tight (hv : Normal V) (hi : j ∈ I) : Tight V I {j} := by
  refine ⟨singleton_subset_iff.mpr hi,singleton_nonempty _,?_⟩
  rw [core_singleton,ncard_singleton]
  exact (hv j).2

lemma Tight.extend (h : Tight V I J) : ∃ P, Block V I P ∧ J ⊆ P := by
  let U := {P | Tight V I P ∧ J ⊆ P}
  obtain ⟨P,⟨hp,hj⟩,hm⟩ := (Set.toFinite U).exists_maximal ⟨J,h,Subset.rfl⟩
  exact ⟨P,⟨hp,fun _ hq hu ↦ hm ⟨hq,hj.trans hu⟩ hu⟩,hj⟩

lemma Normal.block (hv : Normal V) (hj : j ∈ I) : ∃ P, Block V I P ∧ j ∈ P := by
  obtain ⟨P,hp,hj'⟩ := (hv.tight hj).extend
  exact ⟨P,hp,hj' (mem_singleton _)⟩

lemma Tight.union (hp : Tight V I P) (hq : Tight V I Q) (hv : Normal V)
    (hi : Good V I) (h : (P ∩ Q).Nonempty) : Tight V I (P ∪ Q) := by
  have hs := union_subset hp.1 hq.1
  have hn := hp.2.1.mono (subset_union_left (t:=Q))
  refine ⟨hs,hn,?_⟩
  have hl := hi _ hs hn
  have hr := hi _ (inter_subset_left.trans hp.1) h
  have hc := ncard_le_ncard (show core V P ∪ core V Q ⊆ core V (P ∩ Q) from
    union_subset (core_anti inter_subset_left) (core_anti inter_subset_right)) (hv.finite h)
  have ht := ncard_union_add_ncard_inter _ _ (hv.finite hp.2.1) (hv.finite hq.2.1)
  rw [← core_union] at ht
  have := ncard_union_add_ncard_inter P Q
  have := hp.2.2
  have := hq.2.2
  omega

lemma Block.separate (hp : Block V I P) (hq : Block V I Q) (hv : Normal V)
    (hi : Good V I) (hne : P ≠ Q) : n < (core V P ∪ core V Q).ncard := by
  have hu : ¬ Tight V I (P ∪ Q) := by
    intro h
    exact hne ((Subset.antisymm subset_union_left (hp.2 h subset_union_left)).trans
      (Subset.antisymm (hq.2 h subset_union_right) subset_union_right))
  have hd : Disjoint P Q := by
    by_contra hh
    exact hu (hp.1.union hq.1 hv hi (not_disjoint_iff_nonempty_inter.mp hh))
  have hs := union_subset hp.1.1 hq.1.1
  have hn := hp.1.2.1.mono (subset_union_left (t:=Q))
  have hl := hi _ hs hn
  have hm : (core V (P ∪ Q)).ncard + (P ∪ Q).ncard ≠ n := fun h ↦ hu ⟨hs,hn,h⟩
  have ht := ncard_union_add_ncard_inter _ _ (hv.finite hp.1.2.1) (hv.finite hq.1.2.1)
  rw [← core_union] at ht
  have := ncard_union_eq hd
  have := hp.1.2.2
  have := hq.1.2.2
  omega

lemma Block.unique (hp : Block V I P) (hq : Block V I Q) (hv : Normal V)
    (hi : Good V I) (hf : F.Finite) (hc : F.ncard ≤ n)
    (hs : core V P ⊆ F) (ht : core V Q ⊆ F) : P = Q := by
  by_contra hne
  exact (hp.separate hq hv hi hne).not_ge
    ((ncard_le_ncard (union_subset hs ht) hf).trans hc)

lemma Block.miss (hp : Block V I P) (hv : Normal V) (hi : Good V I)
    (hf : F.Finite) (hc : F.ncard + 1 = n) (hd : (core V P \ F).ncard = 1)
    (hq : Block V I Q) : ¬ core V Q ⊆ F := by
  intro he
  have ht := ncard_diff_add_ncard _ _ (hv.finite hp.1.2.1) hf
  obtain rfl := hp.unique hq hv hi ((hv.finite hp.1.2.1).union hf)
    (by omega) subset_union_left (he.trans subset_union_right)
  rw [diff_eq_empty.mpr he,ncard_empty] at hd
  contradiction

end Rota.Delta.Omit
