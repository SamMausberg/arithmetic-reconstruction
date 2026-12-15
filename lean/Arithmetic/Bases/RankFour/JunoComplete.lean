import Arithmetic.Bases.RankFour.JunoSelect
import Arithmetic.Bases.RankFour.JunoStatements

/-! Completing a prescribed symmetric exchange into two rainbow columns. -/

noncomputable section
open Set
namespace Rota.Juno
open Rota.Delta

variable {α : Type*} [Finite α] {Q M : Rank α}
  {D X Y L K : Set α} {a b u v w x y : α}

lemma res_links (hX : M.Base X) (hr : M univ = 5) (hD : M D = 2)
    (ha : M.over D {a,u,w} = 3) :
    Links (M.over D) (M.res {u,w} X) a := by
  have hu : M.over D {u,w} = 2 :=
    triple_pair (by rw [show ({u,w,a} : Set α) = {a,u,w} by ext; simp; tauto]; exact ha)
  have hu' : M {u,w} = 2 := by
    have := M.over_le D {u,w}
    have := M.pair u w
    omega
  have hla := ((M.over D).pair_live (triple_pair ha)).1
  have hc : M.Comp {u,w} (insert a D) := by
    refine ⟨hu',?_,?_⟩
    · have := M.over_insert D a
      rw [show M.over D {a} = 1 from hla] at this
      omega
    · have := M.over_add D {a,u,w}
      rw [union_insert] at this
      rw [insert_union]
      omega
  unfold Links
  rw [M.over_over,union_singleton]
  refine ⟨?_,hc.other_active hX⟩
  have h₁ := hc.res_active hX
  have h₂ := (M.res {u,w} X).mono (show X ∩ (M.over (insert a D)).live ⊆
    (M.over (insert a D)).live from inter_subset_right)
  have h₃ := (M.res {u,w} X).max (M.over (insert a D)).live
  rw [M.res_rank hX] at h₃
  omega

lemma res_project (hX : M.Base X) (D L : Set α) :
    L ⊆ (M.over D).cl (M.res L X).live := by
  apply (M.over D).over_zero_iff.mp
  rw [M.over_over]
  have h₁ := M.over_zero_iff.mpr (M.res_live_spans hX L)
  have h₂ := M.over_anti (show (M.res L X).live ⊆ D ∪ (M.res L X).live from
    subset_union_right) L
  omega

lemma res_live_mono (hX : M.Base X) (h : K ⊆ L) :
    (M.res K X).live ⊆ (M.res L X).live := by
  intro x hx
  have hmem := M.res_live_subset K X hx
  have he : X \ (X \ {x}) = {x} := diff_diff_cancel_left (singleton_subset_iff.mpr hmem)
  have h₁ := M.res_diff hX (show X \ {x} ⊆ X from diff_subset) K
  have h₂ := M.res_diff hX (show X \ {x} ⊆ X from diff_subset) L
  rw [he] at h₁ h₂
  have h₃ := (M.over (X \ {x})).mono h
  rw [Rank.mem_live] at hx ⊢
  have h₄ := (M.res L X).singleton x
  omega

omit [Finite α] in
lemma first_two (h : Q {u,v,w} = 3) : Q {u,v} = 2 ∧ Q {u,w} = 2 := by
  refine ⟨triple_pair h, triple_pair (u := v) ?_⟩
  rw [pair_comm]
  exact h

lemma sparse (hX : M.Base X) (hY : M.Base Y)
    (hu : M.over D {u,v,w} = 3) (ha : M.over D {a,b,u} = 3)
    (he : a ∈ (M.over D).cl {u,v}) :
    Fill (M.over D) (M.res {u,w} X) (M.res {u,v} Y) a b := by
  let Q := M.over D
  obtain ⟨huv,huw⟩ := first_two hu
  have hab := triple_pair ha
  have hl := Q.pair_live hab
  have hov : v ∉ Q.cl {u,w} :=
    last_outside (by rw [pair_comm]; exact hu)
  obtain ⟨x,hx,y,hy,hxy⟩ := choose_away hX D
    (F := Q.cl {u,v}) (G := Q.cl {a,b}) (by rw [Q.cl_rank]; exact huv.le)
    huw (z := u) (Q.subset_cl _ (by simp)) (Q.subset_cl _ (by simp))
    (by rw [Q.cl_closed]; exact last_outside ha)
    (Q.subset_cl _ (by simp)) hov
  have hya := add_third hab hy
  have hyb : Q {a,b,y} = 3 := by
    rw [show ({a,b,y} : Set α) = {y,a,b} by ext; simp; tauto]
    exact hya
  have hax : Q {a,x} = 2 := Q.ind_pair_iff.mpr ⟨hl.1,fun h ↦
    hx ((Q.cl_closed _).subset (Q.cl_mono (singleton_subset_iff.mpr he) h))⟩
  obtain ⟨z,hz,t,ht,hzt⟩ := choose_away hY D
    (F := Q.cl {a,x}) (G := Q.cl {b,y}) (by rw [Q.cl_rank]; exact hax.le)
    huv (z := a) (Q.subset_cl _ (by simp))
    (by exact he) (by rw [Q.cl_closed]; exact third_outside hyb)
    (w := x) (Q.subset_cl _ (by simp)) hx
  have hby : Q {b,y} = 2 :=
    triple_pair (by rw [show ({b,y,a} : Set α) = {a,b,y} by ext; simp; tauto]; exact hyb)
  refine ⟨x,y,z,t,hxy,hzt,?_,?_⟩
  · rw [show ({a,x,z} : Set α) = {z,a,x} by ext; simp; tauto]
    exact add_third hax hz
  · rw [show ({b,y,t} : Set α) = {t,b,y} by ext; simp; tauto]
    exact add_third hby ht


lemma rigid (hX : M.Base X) (hY : M.Base Y) (hr : M univ = 5) (hD : M D = 2)
    (hu : M.over D {u,v,w} = 3) (ha : M.over D {a,b,u} = 3)
    (ha₁ : a ∉ (M.over D).cl {u,v}) (ha₂ : a ∉ (M.over D).cl {u,w})
    (hb₁ : b ∉ (M.over D).cl {u,v}) (hb₂ : b ∉ (M.over D).cl {u,w})
    (hbad : ¬ Fill (M.over D) (M.res {u,w} X) (M.res {u,v} Y) a b)
    (hx : x ∈ (M.res {u} X).live) (hx' : x ∈ (M.over D).live) :
    x ∈ (M.over D).cl {u,w} ∧ M.over D {x,u} = 2 := by
  let Q := M.over D
  obtain ⟨huv,huw⟩ := first_two hu
  have pa := res_links hX hr hD (add_third huw ha₂)
  have pb := res_links hX hr hD (add_third huw hb₂)
  have sa := res_links hY hr hD (add_third huv ha₁)
  have sb := res_links hY hr hD (add_third huv hb₁)
  have hpu := res_project hX D {u,w}
  have hsu := (pair_subset_iff.mp (res_project hY D {u,v})).1
  have hx'' := res_live_mono hX (show ({u} : Set α) ⊆ {u,w} by simp) hx
  have hlow := obstruction ha pa pb sa sb hsu hbad
  have hcl := close_eq hlow huw hpu
  refine ⟨?_,forbidden ha pa pb sa sb (pair_subset_iff.mp hpu).1 hsu hbad hx'' hx'
    (Q.pair_live huw).1⟩
  rw [hcl]
  exact Q.subset_cl _ hx''

lemma line_intersection (h : Q {u,v,w} = 3) (hx : x ∈ Q.cl {u,v}) (hx' : x ∈ Q.cl {u,w}) :
    Q {x,u} ≤ 1 := by
  have h₁ := Q.mono (show ({x,u} : Set α) ⊆ Q.cl {u,v} ∩ Q.cl {u,w} from
    pair_subset_iff.mpr ⟨⟨hx,hx'⟩,⟨Q.subset_cl _ (by simp),Q.subset_cl _ (by simp)⟩⟩)
  have h₂ := Q.mono (show ({u,v,w} : Set α) ⊆ Q.cl {u,v} ∪ Q.cl {u,w} from
    insert_subset_iff.mpr ⟨Or.inl (Q.subset_cl _ (by simp)),pair_subset_iff.mpr
      ⟨Or.inl (Q.subset_cl _ (by simp)),Or.inr (Q.subset_cl _ (by simp))⟩⟩)
  have h₃ := Q.sub (Q.cl {u,v}) (Q.cl {u,w})
  rw [Q.cl_rank,Q.cl_rank] at h₃
  have := Q.pair u v
  have := Q.pair u w
  omega

/-- Complete a fixed pair of outer entries a,b supplied by one exceptional row.
The two remaining rows send independent pairs to the outer columns and retain
bases in the two indicated contractions, in one of the two possible orders. -/
theorem complete (hX : M.Base X) (hY : M.Base Y) (hr : M univ = 5) (hD : M D = 2)
    (hu : M.over D {u,v,w} = 3) (ha : M.over D {a,b,u} = 3) :
    Fill (M.over D) (M.res {u,w} X) (M.res {u,v} Y) a b ∨
    Fill (M.over D) (M.res {u,v} X) (M.res {u,w} Y) a b := by
  let Q := M.over D
  have hu' : Q {u,w,v} = 3 := by rw [pair_comm]; exact hu
  have hb : Q {b,a,u} = 3 := by
    rw [show ({b,a,u} : Set α) = {a,b,u} by ext; simp; tauto]
    exact ha
  by_cases ha₁ : a ∈ Q.cl {u,v}
  · exact Or.inl (sparse hX hY hu ha ha₁)
  by_cases ha₂ : a ∈ Q.cl {u,w}
  · exact Or.inr (sparse hX hY hu' ha ha₂)
  by_cases hb₁ : b ∈ Q.cl {u,v}
  · exact Or.inl (fill_swap (sparse hX hY hu hb hb₁))
  by_cases hb₂ : b ∈ Q.cl {u,w}
  · exact Or.inr (fill_swap (sparse hX hY hu' hb hb₂))
  by_contra! h
  have hp : 0 < Q (M.res {u} X).live := by
    have hm := Q.mono (res_project hX D {u})
    rw [Q.cl_rank,show Q {u} = 1 from (Q.pair_live (triple_pair hu)).1] at hm
    exact hm
  obtain ⟨x,hx,hx'⟩ := Q.rank_pos_iff.mp hp
  obtain ⟨h₁,h₂⟩ := rigid hX hY hr hD hu ha ha₁ ha₂ hb₁ hb₂ h.1 hx hx'
  have h₃ := (rigid hX hY hr hD hu' ha ha₂ ha₁ hb₂ hb₁ h.2 hx hx').1
  have h₄ := line_intersection hu h₃ h₁
  omega

theorem complete_verified (α : Type*) [Finite α] : CompleteStatement α :=
  by intro M D X Y u v w a b; exact complete

end Rota.Juno
