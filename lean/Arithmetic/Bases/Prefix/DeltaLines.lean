import Arithmetic.Bases.Prefix.DeltaPlane
import Arithmetic.Bases.Prefix.DeltaLocal

/-! The three-dimensional part of a last-row prefix. Three columns
    through a triangle suffice if their lines are distinct and have no
    common nonloop. -/
noncomputable section
open Set Function
namespace Rota.Delta.Rank

variable {α : Type*} {R : Rank α} {A B S : Set α}
  {a b c x y z u : α}

def Concurrent (R : Rank α) (a b c x y z : α) : Prop :=
  ∃ w ∈ R.live, w ∈ R.cl {a,x} ∧ w ∈ R.cl {b,y} ∧ w ∈ R.cl {c,z}

lemma Concurrent.rot (h : R.Concurrent a b c x y z) : R.Concurrent b c a y z x := by
  obtain ⟨w,hw,ha,hb,hc⟩ := h
  exact ⟨w,hw,hb,hc,ha⟩

/-- A triangle and its chosen extra labels, giving three distinct lines
    with no common nonloop. -/
structure Triangle (R : Rank α) (a b c x y z : α) : Prop where
  ax : R {a,x} = 2
  by' : R {b,y} = 2
  cz : R {c,z} = 2
  ab : 3 ≤ R ({a,x} ∪ {b,y})
  bc : 3 ≤ R ({b,y} ∪ {c,z})
  ca : 3 ≤ R ({c,z} ∪ {a,x})
  no : ¬ R.Concurrent a b c x y z

variable [Finite α]

lemma line_meet_rank (ha : R A = 2) (hb : R B = 2) (hu : 3 ≤ R (A ∪ B))
    (h₁ : R.over A S = 0) (h₂ : R.over B S = 0) : R S ≤ 1 :=
  (R.mono (subset_inter (R.over_zero_iff.mp h₁) (R.over_zero_iff.mp h₂))).trans
    (R.plane_meet ha hb hu)

lemma Triangle.sum (h : R.Triangle a b c x y z) (hn : R univ = 3) (S : Set α) :
    R S ≤ R.over {a,x} S + R.over {b,y} S + R.over {c,z} S := by
  have hcap := R.max S
  have h₀ (h₁ : R.over {a,x} S = 0) (h₂ : R.over {b,y} S = 0)
      (h₃ : R.over {c,z} S = 0) : R S = 0 := by
    by_contra he
    obtain ⟨w,hw,hl⟩ := R.rank_pos_iff.mp (Nat.pos_of_ne_zero he)
    exact h.no ⟨w,hl,R.over_zero_iff.mp h₁ hw,R.over_zero_iff.mp h₂ hw,
      R.over_zero_iff.mp h₃ hw⟩
  have h₁ := line_meet_rank (S:=S) h.ax h.by' h.ab
  have h₂ := line_meet_rank (S:=S) h.by' h.cz h.bc
  have h₃ := line_meet_rank (S:=S) h.cz h.ax h.ca
  have cap {U : Set α} (hr : R U = 2) : R S ≤ R.over U S + 2 := by
    rw [← hr,R.over_add]
    exact R.mono subset_union_right
  have ha := cap h.ax
  have hb := cap h.by'
  have hc := cap h.cz
  by_cases hax : R.over {a,x} S = 0 <;>
    by_cases hby : R.over {b,y} S = 0 <;>
    by_cases hcz : R.over {c,z} S = 0
  · have := h₀ hax hby hcz; omega
  · have := h₁ hax hby; omega
  · have := h₃ hcz hax; omega
  · omega
  · have := h₂ hby hcz; omega
  · omega
  · omega
  · omega

lemma sparse_triangle (h : R.Tri a b c) (hx : R.Tri b c x)
    (hy : R.Tri c a y) (hz : R.Tri a b z) (hm : x ∈ R.cl {a,b}) :
    R.Triangle a b c z x y := by
  refine ⟨hz.right.fst,hx.right.fst,hy.right.fst,hz.joint _ (mem_insert _ _),
    hx.joint _ (mem_insert _ _),hy.joint _ (mem_insert _ _),?_⟩
  have he : R.cl {b,x} = R.cl {a,b} := R.cl_eq_of_sub
    (pair_subset_iff.mpr ⟨R.subset_cl _ (by simp),hm⟩) (hx.right.fst.trans h.fst.symm)
  have ha : a ∈ R.cl {b,x} := by rw [he]; exact R.subset_cl _ (mem_insert _ _)
  rintro ⟨w,hw,h₁,h₂,h₃⟩
  have hw' := R.plane_parallel hz.right.fst hx.right.fst (hz.joint _ (mem_insert _ _))
    ⟨R.subset_cl _ (mem_insert _ _),ha⟩ ⟨h₁,h₂⟩ hw
  exact hy.left.out (R.point_in_closed h₃ hw')

/-- A point on no side of the coordinate triangle. -/
def Interior (R : Rank α) (a b c x : α) : Prop :=
  R.Tri a b x ∧ R.Tri b c x ∧ R.Tri c a x

omit [Finite α] in
lemma Interior.rot (h : R.Interior a b c x) : R.Interior b c a x := ⟨h.2.1,h.2.2,h.1⟩

omit [Finite α] in
lemma dense_failure (hx : R.Interior a b c x) (hy : R.Interior a b c y)
    (hz : R.Interior a b c z) (hn : ¬ R.Triangle a b c x y z) :
    R.Concurrent a b c x y z := by
  by_contra h
  exact hn ⟨hx.1.right.fst,hy.2.1.right.fst,hz.2.2.right.fst,hx.1.joint _ (mem_insert _ _),
    hy.2.1.joint _ (mem_insert _ _),hz.2.2.joint _ (mem_insert _ _),h⟩

lemma forced_line (hx : R.Interior a b c x) (hu : R.Interior a b c u)
    (hy : R.Interior a b c y) (hz : R.Interior a b c z)
    (h : R.Concurrent a b c x y z) (h' : R.Concurrent a b c u y z) :
    R.cl {a,x} = R.cl {a,u} := by
  obtain ⟨w,hw,hwx,hwy,hwz⟩ := h
  obtain ⟨v,hv,hvu,hvy,hvz⟩ := h'
  have hp := R.plane_parallel hy.2.1.right.fst hz.2.2.right.fst
    (hy.2.1.joint _ (mem_insert _ _)) ⟨hwy,hwz⟩ ⟨hvy,hvz⟩ hv
  have hw' : w ∈ R.cl {a,u} := R.point_in_closed hvu hp
  have ha : a ∉ R.cl {w} := fun hh ↦ hy.1.out (R.point_in_closed hwy hh)
  have he := R.ind_pair_iff.mpr ⟨hw,ha⟩
  have he₁ : R.cl {w,a} = R.cl {a,x} := R.cl_eq_of_sub
    (pair_subset_iff.mpr ⟨hwx,R.subset_cl _ (mem_insert _ _)⟩)
    (he.trans hx.1.right.fst.symm)
  have he₂ : R.cl {w,a} = R.cl {a,u} := R.cl_eq_of_sub
    (pair_subset_iff.mpr ⟨hw',R.subset_cl _ (mem_insert _ _)⟩)
    (he.trans hu.1.right.fst.symm)
  exact he₁.symm.trans he₂

lemma forced_point (hx : R.Interior a b c x) (hu : R.Interior a b c u)
    (hy : R.Interior a b c y) (hz : R.Interior a b c z)
    (h₁ : ¬ R.Triangle a b c x y z) (h₂ : ¬ R.Triangle a b c u y z)
    (h₃ : ¬ R.Triangle a b c y x z) (h₄ : ¬ R.Triangle a b c y u z) :
    x ∈ R.cl {u} := by
  have ha := forced_line hx hu hy hz (dense_failure hx hy hz h₁) (dense_failure hu hy hz h₂)
  have hb := forced_line hx.rot hu.rot hz.rot hy.rot (dense_failure hy hx hz h₃).rot
    (dense_failure hy hu hz h₄).rot
  have hx' : x ∈ R.cl {a,u} := ha.subset (R.subset_cl _ (by simp))
  have hx'' : x ∈ R.cl {b,u} := hb.subset (R.subset_cl _ (by simp))
  exact R.plane_parallel hu.1.right.fst hu.2.1.right.fst (hu.1.joint _ (mem_insert _ _))
    ⟨hx',hx''⟩ ⟨R.subset_cl _ (by simp),R.subset_cl _ (by simp)⟩ hu.1.rot.rot.live

end Rota.Delta.Rank
