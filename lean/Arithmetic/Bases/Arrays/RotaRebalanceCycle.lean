import Arithmetic.Bases.Arrays.RotaExchange

/-!
# A constrained symmetric exchange

For disjoint bases C,D and movable portions A,Y, if A is larger than the
immovable part of D, some nonempty subsets of A and Y may be exchanged.

A minimal nonempty set supporting an outgoing arc at every vertex plays
the role of a shortest directed cycle. Removing any one vertex exhibits
a predecessor for which it is the only available successor.
-/

noncomputable section
namespace Rota.SparseRows
open Set Matroid
open scoped Classical

variable {α : Type*} {M : Matroid α} {C D A Y S : Set α}

private lemma minimal [Fintype α] (V : Set α) (r : α → α → Prop)
    (hne : V.Nonempty) (hirr : ∀ x, ¬ r x x) (hout : ∀ x ∈ V, ∃ y ∈ V, r x y) :
    ∃ S ⊆ V, S.Nonempty ∧
      ∀ y ∈ S, ∃ x ∈ S, r x y ∧ ∀ z ∈ S, r x z → z = y := by
  let P (S : Set α) := S ⊆ V ∧ S.Nonempty ∧ ∀ x ∈ S, ∃ y ∈ S, r x y
  let G := Finset.univ.filter P
  have hG : G.Nonempty := ⟨V, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, subset_rfl, hne, hout⟩⟩
  obtain ⟨S, hS, hmin⟩ := G.exists_min_image Set.ncard hG
  obtain ⟨hsub, hne', hn⟩ := (Finset.mem_filter.mp hS).2
  refine ⟨S, hsub, hne', ?_⟩
  intro y hy
  have hbad : ¬ ∀ x ∈ S \ {y}, ∃ z ∈ S \ {y}, r x z := by
    intro h
    obtain ⟨z,hz,hr⟩ := hn y hy
    have hne'' : (S \ {y}).Nonempty := ⟨z,hz,by rintro (rfl : z = y); exact hirr _ hr⟩
    have hc := hmin (S \ {y}) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,diff_subset.trans hsub,hne'',h⟩)
    have := ncard_diff_singleton_add_one hy
    omega
  obtain ⟨x,hx⟩ := not_forall.mp hbad
  obtain ⟨hxm,hx'⟩ := Classical.not_imp.mp hx
  have only (z : α) (hz : z ∈ S) (hr : r x z) : z = y := by
    by_contra h
    exact hx' ⟨z,⟨hz,h⟩,hr⟩
  obtain ⟨z,hz,hr⟩ := hn x hxm.1
  exact ⟨x,hxm.1,only z hz hr ▸ hr,only⟩

private def arc (M : Matroid α) (C D : Set α) (x y : α) : Prop :=
  (x ∈ C ∧ y ∈ D ∧ y ∈ M.fundCircuit x D) ∨
  (x ∈ D ∧ y ∈ C ∧ y ∈ M.fundCircuit x C)

private lemma swap_span (hc : M.IsBase C) (hd : M.IsBase D) (hdj : Disjoint C D)
    (h : ∀ y ∈ S, ∃ x ∈ S, arc M C D x y ∧ ∀ z ∈ S, arc M C D x z → z = y) :
    C ⊆ M.closure ((C \ (C ∩ S)) ∪ (D ∩ S)) := by
  intro y hy
  by_cases hs : y ∈ S
  · obtain ⟨x,hx,har,honly⟩ := h y hs
    have ha := har.resolve_left (fun ha => Set.disjoint_left.mp hdj hy ha.2.1)
    have hcl : x ∈ M.closure C := hc.closure_eq.symm ▸ hd.subset_ground ha.1
    have hxc : x ∉ C := Set.disjoint_right.mp hdj ha.1
    have hf := hc.indep.fundCircuit_isCircuit hcl hxc
    refine M.closure_mono ?_ (hf.mem_closure_diff_singleton_of_mem ha.2.2)
    rintro z ⟨hz,hne⟩
    rcases M.fundCircuit_subset_insert x C hz with rfl|hzc
    · exact Or.inr ⟨ha.1,hx⟩
    · exact Or.inl ⟨hzc,fun hz' =>
        hne (honly z hz'.2 (Or.inr ⟨ha.1,hzc,hz⟩))⟩
  · have hsub : (C \ (C ∩ S)) ∪ (D ∩ S) ⊆ M.E :=
      union_subset (diff_subset.trans hc.subset_ground)
        (inter_subset_left.trans hd.subset_ground)
    exact M.subset_closure _ hsub (Or.inl ⟨hy, fun hh => hs hh.2⟩)

variable [Fintype α]

private lemma base_le (hc : M.IsBase C) (h : C ⊆ M.closure D) : C.ncard ≤ D.ncard := by
  have he := hc.indep.encard_le_eRk_of_subset h
  rw [M.eRk_closure_eq] at he
  have ha := he.trans (M.eRk_le_encard D)
  rw [← (Set.toFinite C).cast_ncard_eq, ← (Set.toFinite D).cast_ncard_eq] at ha
  exact_mod_cast ha

private lemma base_equal (hc : M.IsBase C) (h : C ⊆ M.closure D)
    (he : C.ncard = D.ncard) : M.IsBase D := by
  refine span_contains_base hc h ?_
  rw [← (Set.toFinite D).cast_ncard_eq, ← he, (Set.toFinite C).cast_ncard_eq,
    hc.encard_eq_eRank]

/-- The immovable labels need not be distinct as matroid points. -/
theorem movable_exchange (hc : M.IsBase C) (hd : M.IsBase D) (hdj : Disjoint C D)
    (ha : A ⊆ C) (_hy : Y ⊆ D) (hsize : (D \ Y).ncard < A.ncard) :
    ∃ X ⊆ A, ∃ Z ⊆ Y, X.Nonempty ∧ X.ncard = Z.ncard ∧
      M.IsBase ((C \ X) ∪ Z) ∧ M.IsBase ((D \ Z) ∪ X) := by
  let F := (C \ A) ∪ (D \ Y)
  have hlt : F.ncard < C.ncard := by
    have hu : F.ncard ≤ (C \ A).ncard + (D \ Y).ncard := ncard_union_le _ _
    have he := ncard_diff_add_ncard_of_subset ha
    omega
  let V := (C ∪ D) \ M.closure F
  have hne : V.Nonempty := by
    have hns : ¬ C ⊆ M.closure F := fun h => hlt.not_ge (base_le hc h)
    obtain ⟨x,hx,hf⟩ := Set.not_subset.mp hns
    exact ⟨x,Or.inl hx,hf⟩
  have hi (x : α) : ¬ arc M C D x x := by
    rintro (h|h)
    · exact Set.disjoint_left.mp hdj h.1 h.2.1
    · exact Set.disjoint_left.mp hdj h.2.1 h.1
  have ho (x : α) (hx : x ∈ V) : ∃ y ∈ V, arc M C D x y := by
    have hout : x ∉ M.closure (M.closure F) := by rw [M.closure_closure]; exact hx.2
    rcases hx.1 with h|h
    · have hcl : x ∈ M.closure D := hd.closure_eq.symm ▸ hc.subset_ground h
      obtain ⟨y,hy,hyf,hyo⟩ := find_outside_circuit hd.indep hcl
        (Set.disjoint_left.mp hdj h) hout
      exact ⟨y,⟨Or.inr hy,hyo⟩,Or.inl ⟨h,hy,hyf⟩⟩
    · have hcl : x ∈ M.closure C := hc.closure_eq.symm ▸ hd.subset_ground h
      obtain ⟨y,hy,hyf,hyo⟩ := find_outside_circuit hc.indep hcl
        (Set.disjoint_right.mp hdj h) hout
      exact ⟨y,⟨Or.inl hy,hyo⟩,Or.inr ⟨h,hy,hyf⟩⟩
  obtain ⟨S,hsv,hs,hn⟩ := minimal V (arc M C D) hne hi ho
  have hF : F ⊆ M.E :=
    union_subset (diff_subset.trans hc.subset_ground) (diff_subset.trans hd.subset_ground)
  have hx : C ∩ S ⊆ A := by
    rintro x ⟨hxc,hxs⟩
    by_contra h
    exact (hsv hxs).2 (M.subset_closure _ hF (Or.inl ⟨hxc,h⟩))
  have hz : D ∩ S ⊆ Y := by
    rintro z ⟨hzd,hzs⟩
    by_contra h
    exact (hsv hzs).2 (M.subset_closure _ hF (Or.inr ⟨hzd,h⟩))
  have hn' : (C ∩ S).Nonempty := by
    obtain ⟨y,hys⟩ := hs
    obtain ⟨x,hxs,h,-⟩ := hn y hys
    rcases h with h|h
    · exact ⟨x,h.1,hxs⟩
    · exact ⟨y,h.2.1,hys⟩
  have h1 := swap_span hc hd hdj hn
  have h2 := swap_span hd hc hdj.symm (S := S) (by
    intro y hys
    obtain ⟨x,hxs,h,h'⟩ := hn y hys
    exact ⟨x,hxs,h.symm,fun z hz hr => h' z hz hr.symm⟩)
  have h3 := base_le hc h1
  have h4 := base_le hd h2
  have e1 := ncard_diff_add_ncard_of_subset (inter_subset_left (s := C) (t := S))
  have e2 := ncard_diff_add_ncard_of_subset (inter_subset_left (s := D) (t := S))
  have e3 := ncard_union_eq (disjoint_of_subset diff_subset inter_subset_left hdj :
    Disjoint (C \ (C ∩ S)) (D ∩ S))
  have e4 := ncard_union_eq (disjoint_of_subset diff_subset inter_subset_left hdj.symm :
    Disjoint (D \ (D ∩ S)) (C ∩ S))
  exact ⟨C ∩ S,hx,D ∩ S,hz,hn',by omega,base_equal hc h1 (by omega),
    base_equal hd h2 (by omega)⟩

end Rota.SparseRows
