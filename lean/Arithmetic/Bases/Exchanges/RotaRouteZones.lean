import Arithmetic.Bases.Exchanges.RotaRouteCall

/-!
# Separation of the four footprints
-/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l m m' r s t : ι} {S A B C D T E : Set ι} {H : Set α} {o : Option ι}
    {L : ι → Option ι → Set (ι × ι)} {R : Routes ι} {Good : (ι → ι → α) → Prop}


def rights (l m m' : ι) (B C D : Set ι) : Set ι :=
  insert l B ∪ insert m C ∪ insert m' D

def whole (l m m' : ι) (A B C D : Set ι) : Set ι :=
  insert l (insert m (insert m' (A ∪ B ∪ C ∪ D)))

lemma whole_eq : whole l m m' A B C D = A ∪ rights l m m' B C D := by
  simp only [whole,rights,Set.insert_union,Set.union_insert,Set.union_assoc,Set.insert_comm]

structure Zones (j l m m' : ι) (S A B C D : Set ι) : Prop where
  keep : whole l m m' A B C D ⊆ S
  sites : Disjoint ({j,l,m,m'} : Set ι) (A ∪ B ∪ C ∪ D)
  left : Disjoint (insert j A) (rights l m m' B C D)
  mid : Disjoint (insert l B) (insert m C)
  last : Disjoint (insert l B ∪ insert m C) (insert m' D)

namespace Zones

lemma mk' (hsub : whole l m m' A B C D ⊆ S)
    (hl : l ≠ j) (hm : m ≠ j ∧ m ≠ l) (hm' : m' ≠ j ∧ m' ≠ l ∧ m' ≠ m)
    (he : Disjoint ({j,l,m,m'} : Set ι) (A ∪ B ∪ C ∪ D))
    (hab : Disjoint A B) (hac : Disjoint A C) (had : Disjoint A D)
    (hbc : Disjoint B C) (hbd : Disjoint B D) (hcd : Disjoint C D) :
    Zones j l m m' S A B C D := by
  refine ⟨hsub,he,?_,?_,?_⟩
  all_goals
    simp only [rights,Set.disjoint_insert_left,Set.disjoint_insert_right,Set.disjoint_union_left,
      Set.disjoint_union_right,Set.disjoint_singleton_left,Set.mem_insert_iff,Set.mem_union,
      not_or] at he ⊢
    grind

variable (z : Zones j l m m' S A B C D)
lemma source : A ⊆ whole l m m' A B C D := by
  rw [whole_eq]
  exact Set.subset_union_left

lemma others : rights l m m' B C D ⊆ whole l m m' A B C D := by
  rw [whole_eq]
  exact Set.subset_union_right

include z

lemma others_sub : rights l m m' B C D ⊆ S := others.trans z.keep

omit z in
lemma left_sub : insert j A ⊆ insert j (whole l m m' A B C D) :=
  Set.insert_subset_insert source

lemma todo_sub : A ∪ B ∪ C ∪ D ⊆ S :=
  (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
    ((Set.subset_insert _ _).trans z.keep))

lemma fresh (h : Safe c P S (insert j A) Y Z)
    (hf : Agree Y X (whole l m m' A B C D)) : Agree Z X (rights l m m' B C D) := by
  intro b hb k
  exact (h.keep b (z.others_sub hb) (fun ha => Set.disjoint_left.mp z.left ha hb) k).trans
    (hf b (others hb) k)

lemma after_step (h : Safe c P S {j,l,m,m'} Y Z)
    (hf : Agree Y X (rights l m m' B C D)) : Agree Z X (B ∪ C ∪ D) := by
  have hsub : B ∪ C ∪ D ⊆ A ∪ B ∪ C ∪ D := Set.union_subset_union_left _
    (Set.union_subset_union_left _ Set.subset_union_right)
  have hsub' : B ∪ C ∪ D ⊆ rights l m m' B C D := Set.union_subset_union
    (Set.union_subset_union (Set.subset_insert _ _) (Set.subset_insert _ _)) (Set.subset_insert _ _)
  intro b hb k
  exact (h.keep b (z.todo_sub (hsub hb)) (fun ha => Set.disjoint_left.mp z.sites ha (hsub hb)) k).trans
    (hf b (hsub' hb) k)

end Zones
end Rota.Girth.Four
