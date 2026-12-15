import Arithmetic.Bases.Exchanges.RotaRouteCriterion

/-!
# Counting repeated points outside the exception set

Each marked occurrence receives an individual name. Two occurrences
whose original point is marked can never lie in one column because
the frozen part of a column is independent.
-/
noncomputable section
namespace Rota.Girth.Route
open Matroid Set
open scoped Classical

variable {β ι : Type*} {N : Matroid β} {B : ι → Set β} {W : Set β}
  {x y : Labels B} {n d μ : ℕ}

def splitName (W : Set β) (x : Labels B) : Labels B ⊕ β :=
  if point x ∈ W then Sum.inl x else Sum.inr (point x)

lemma splitName.point_eq (h : splitName W x = splitName W y) : point x = point y := by
  unfold splitName at h
  split_ifs at h
  all_goals first | exact congrArg point (Sum.inl.inj h) | exact Sum.inr.inj h

lemma splitName.marked (h : point x ∈ W) (e : splitName W y = splitName W x) : y = x := by
  have hy : point y ∈ W := (splitName.point_eq e).symm ▸ h
  unfold splitName at e
  rw [if_pos h,if_pos hy] at e
  exact Sum.inl.inj e

lemma splitName.ordinary (h : point x ∉ W) (e : point y = point x) :
    splitName W y = splitName W x := by simp [splitName,e,h]

variable [Fintype ι] [Fintype (Labels B)]

lemma splitName.mult (hu : 1 ≤ μ) (hmult : ∀ b ∉ W, {i | b ∈ B i}.ncard ≤ μ)
    (b : Labels B ⊕ β) : {x : Labels B | splitName W x = b}.ncard ≤ μ := by
  let H := {x : Labels B | splitName W x = b}
  by_cases hn : H.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have he : splitName W x = b := hx
    by_cases hw : point x ∈ W
    · have hs : H ⊆ {x} := fun y hy => splitName.marked hw ((show splitName W y = b from hy).trans he.symm)
      exact (Set.ncard_le_ncard hs).trans ((Set.ncard_singleton _).le.trans hu)
    have hpt (y : Labels B) (hy : y ∈ H) : point y = point x :=
      splitName.point_eq ((show splitName W y = b from hy).trans he.symm)
    have hi : Set.InjOn Sigma.fst H := fun a ha a' ha' e =>
      point_inj_row B a'.1 e rfl ((hpt a ha).trans (hpt a' ha').symm)
    change H.ncard ≤ μ
    rw [← Set.ncard_image_of_injOn hi]
    apply le_trans (Set.ncard_le_ncard ?_) (hmult (point x) hw)
    rintro _ ⟨y,hy,rfl⟩
    change point x ∈ B y.1
    rw [← hpt y hy]
    exact y.2.property
  change H.ncard ≤ μ
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]
  exact Nat.zero_le _

omit [Fintype ι] in
lemma mark_bound (hW : ∀ i, (W ∩ B i).ncard ≤ d) (i : ι) :
    (point (B:=B) ⁻¹' W ∩ {x | x.1 = i}).ncard ≤ d := by
  let T := (point (B := B) ⁻¹' W) ∩ fiber Sigma.fst i
  have hi : Set.InjOn point T := (point_inj_row B i).mono Set.inter_subset_right
  change T.ncard ≤ d
  rw [← Set.ncard_image_of_injOn hi]
  have hf : (B i).Finite := by
    rw [← row_image B i]
    exact (Set.toFinite _).image _
  refine (Set.ncard_le_ncard ?_ (hf.subset Set.inter_subset_right)).trans (hW i)
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨hy.1, (show y.1 = i from hy.2) ▸ y.2.property⟩

omit [Fintype ι] in
lemma splitName.high (hB : ∀ i, N.IsBase (B i))
    (hh : ∀ C ⊆ ⋃ i, B i, N.IsCircuit C → C.ncard ≤ n-d → C ⊆ W)
    (A : Set (Labels B)) (hi : Set.InjOn (splitName W) A)
    (hw : (N.comap point).Indep (A ∩ point ⁻¹' W))
    (hs : A.ncard ≤ n-d) : (N.comap point).Indep A := by
  obtain ⟨hW,hpt⟩ := Matroid.comap_indep_iff.mp hw
  refine Matroid.comap_indep_iff.mpr ⟨?_,?_⟩
  · by_contra hn
    have hd : N.Dep (point '' A) := by
      refine Matroid.dep_iff.mpr ⟨hn,?_⟩
      rintro _ ⟨x,_,rfl⟩
      exact (hB x.1).subset_ground x.2.property
    obtain ⟨C,hC,hdep⟩ := hd.exists_isCircuit_subset
    have hc : C ⊆ ⋃ i, B i := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := hC hz
      exact Set.mem_iUnion.mpr ⟨x.1,x.2.property⟩
    have hz := hh C hc hdep ((Set.ncard_le_ncard hC).trans (le_trans Set.ncard_image_le hs))
    apply hdep.not_indep
    apply hW.subset
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hC hy
    exact ⟨x,⟨hx,hz hy⟩,rfl⟩
  intro x hx y hy he
  by_cases h : point y ∈ W
  · exact hpt ⟨hx,show point x ∈ W from he.symm ▸ h⟩ ⟨hy,h⟩ he
  exact hi hx hy (splitName.ordinary h he)

end Rota.Girth.Route
