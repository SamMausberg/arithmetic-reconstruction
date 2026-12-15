import Arithmetic.Bases.Packing.RotaChargeRank

/-! We exhaust the private colours before increasing a column's counter. -/
noncomputable section
namespace Rota.Charge
open Matroid Girth Path Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {A B T E : Set α} {x : α}
open Finset
variable [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
  {c b : α → ι} {f : α} {R R' : Finset α} {P U : ι ⊕ α → Finset (ι ⊕ α)}
  {t v m : ℕ} {n : ι → ℕ} {j k : ι}


def cells (T : Set α) (b : α → ι) (j : ι) := {x ∈ T | b x = j}
def base (b : α → ι) (f : α) (R : Finset α) (j : ι) : Set α := ↑(col b f R j)
def free (R : Finset α) (T : Set α) : Set α := (R : Set α) \ T
def used (R : Finset α) (T : Set α) : Set α := (R : Set α) ∩ T

def Quiet (M : Matroid α) (T : Set α) (b : α → ι) (f : α) (R : Finset α) : Prop :=
  ∀ j, free R T ⊆ M.closure (base b f R j)

omit [Fintype α] [Fintype ι] in
lemma base_mono (b : α → ι) (f : α) (j : ι) (hr : R ⊆ R') :
    base b f R j ⊆ base b f R' j :=
  coe_subset.mpr (filter_subset_filter _ hr)

omit [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] in
lemma used_mono (T : Set α) (hr : R ⊆ R') : used R T ⊆ used R' T :=
  fun _ h => ⟨hr h.1,h.2⟩

omit [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι] in
lemma free_mono (T : Set α) (hr : R ⊆ R') : free R T ⊆ free R' T :=
  fun _ h => ⟨hr h.1,h.2⟩

omit [Fintype α] [Fintype ι] in
lemma Quiet.transfer (hs : Quiet M T b f R) (j k : ι)
    (hx : x ∈ M.closure (base b f R k)) :
    x ∈ M.closure (base b f R j ∪ cells T b k) := by
  rw [← M.closure_union_closure_left_eq]
  refine M.closure_mono ?_ hx
  intro y hy
  obtain ⟨h,hb⟩ := mem_filter.mp hy
  by_cases ht : y ∈ T
  · exact Or.inr ⟨ht,hb.2⟩
  exact Or.inl (hs j ⟨h,ht⟩)

omit [Fintype ι] in
lemma Quiet.pay_total (hs : Quiet M T b f R) (hr : R ⊆ R')
    (hb : ∀ i, M.IsBase (fiber b i)) (ht : x ∈ T)
    (hx : x ∉ M.closure (base b f R j)) (hx' : x ∈ M.closure (base b f R' j)) :
    due M (free R' T) T + (used R T).ncard + 1 ≤
    due M (free R T) T + (used R' T).ncard := by
  have hu := used_mono T hr
  by_cases he : used R T = used R' T
  · let D := base b f R j ∩ T
    have ho : x ∉ M.closure (free R T ∪ D) := by
      intro h
      refine hx (M.closure_subset_closure_of_subset_closure ?_ h)
      refine Set.union_subset (hs j) ?_
      exact (Set.inter_subset_left (s := base b f R j) (t := T)).trans
        (M.subset_closure _ (fun y _ => all_ground hb y))
    have hin : x ∈ M.closure (free R T ∪ T) :=
      M.subset_closure _ (fun y _ => all_ground hb y) (Or.inr ht)
    have hnew : x ∈ M.closure (free R' T ∪ D) := by
      refine M.closure_mono ?_ hx'
      intro y hy
      obtain ⟨hy',hy''⟩ := mem_filter.mp hy
      by_cases ht' : y ∈ T
      · have hmem : y ∈ used R T := he.symm ▸ (show y ∈ used R' T from ⟨hy',ht'⟩)
        exact Or.inr ⟨mem_filter.mpr ⟨hmem.1,hy''⟩,ht'⟩
      exact Or.inl ⟨hy',ht'⟩
    have hd := due_new_dependency (free_mono _ hr) (Set.inter_subset_right (s := base b f R j))
      (all_ground hb x) ho hin hnew
    rw [he]
    omega
  have hd := due_mono M T (free_mono T hr)
  have hu' := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hu he)
  omega

end Rota.Charge
