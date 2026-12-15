import Arithmetic.Bases.Prefix.DeltaWindow
import Arithmetic.Bases.Prefix.DeltaCircuit

/-! Coordinate projections along a basis and the local test on a triple. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} {R : Rank α} {B C D S T X : Set α} {x y i j k : α}
  {f : α → α}

namespace Rank

/-- The label x supports coordinate i of B. -/
def Hits (R : Rank α) (B : Set α) (x i : α) : Prop := x ∉ R.cl (B \ {i})

/-- In projection onto j,k the two labels are not parallel with full support. -/
def Clear (R : Rank α) (B : Set α) (x y j k : α) : Prop :=
  ¬ (R.Hits B x j ∧ R.Hits B x k ∧ R.Hits B y j ∧ R.Hits B y k ∧
    R.over (B \ {j,k}) {x,y} ≤ 1)

/-- The test for a consecutive triple of coordinates. -/
def Good (R : Rank α) (B : Set α) (f : α → α) (i j k : α) : Prop :=
  R.Clear B (f i) (f j) j k

/-- In projection onto D, the label is spanned by S. -/
def Blocked (R : Rank α) (B D S : Set α) (x : α) : Prop :=
  x ∈ R.cl ((B \ D) ∪ S)

lemma Hits.mono (hx : R.Hits B x i) (hi : i ∈ D) : x ∉ R.cl (B \ D) :=
  fun h ↦ hx (R.cl_mono (diff_subset_diff_right (singleton_subset_iff.mpr hi)) h)

lemma Blocked.mono (hx : R.Blocked B D S x) (ht : T ⊆ D) : R.Blocked B T S x :=
  R.cl_mono (union_subset_union_left S (diff_subset_diff_right ht)) hx

lemma hits_iff (R : Rank α) (B : Set α) (x i : α) :
    R.Hits B x i ↔ R.over (B \ {i}) {x} = 1 := by
  rw [Hits,R.mem_cl_iff]
  have hh := (R.over (B \ {i})).singleton x
  omega

lemma Hits.live (hx : R.Hits B x i) (hi : i ∈ D) : x ∈ (R.over (B \ D)).live := by
  have h := hx.mono hi
  rw [R.mem_cl_iff] at h
  have hh := (R.over (B \ D)).singleton x
  rw [mem_live]
  omega

variable [Finite α]

lemma projection (hB : R.Base B) (S : Set α) (hd : D ⊆ B) :
    R.res S B D = R.over (B \ D) S := by
  have hh := R.res_diff hB (show B \ D ⊆ B from diff_subset) S
  rwa [diff_diff_cancel_left hd] at hh

lemma hits_res (hB : R.Base B) (hi : i ∈ B) :
    R.Hits B x i ↔ i ∈ (R.res {x} B).live := by
  rw [mem_live,projection hB _ (singleton_subset_iff.mpr hi),hits_iff]

lemma res_live_not_spanned (hB : R.Base B) (hi : i ∈ (R.res S B).live) :
    ¬ S ⊆ R.cl (B \ {i}) := by
  have hi' := R.res_live_subset S B hi
  rw [mem_live,projection hB _ (singleton_subset_iff.mpr hi')] at hi
  rw [← R.over_zero_iff]
  omega

lemma Blocked.nonloop (hx : R.Blocked B D S x) (hB : R.Base B) (hd : D ⊆ B)
    (hi : i ∈ D) (hs : R.Hits B x i) : i ∈ (R.res S B).live := by
  have hi' := hd hi
  have hh := hx.mono (singleton_subset_iff.mpr hi)
  rw [mem_live,projection hB _ (singleton_subset_iff.mpr hi')]
  have hr' := (R.res S B).singleton i
  rw [projection hB _ (singleton_subset_iff.mpr hi')] at hr'
  by_contra he
  have hzero : R.over (B \ {i}) S = 0 := by omega
  have hc := R.cl_eq (show B \ {i} ⊆ (B \ {i}) ∪ S from subset_union_left)
    ((R.over_zero_iff_rank _ _).mp hzero).symm
  exact hs (hc.symm.subset hh)

lemma rank_on_class (hB : R.Base B) (hc : C ⊆ (R.res S B).live)
    (hr : R.res S B C = 1) (hd : D ⊆ C) (hn : D.Nonempty) :
    R.over (B \ D) S = 1 := by
  rw [← projection hB _ (hd.trans (hc.trans (R.res_live_subset S B)))]
  obtain ⟨i,hi⟩ := hn
  exact ((R.res S B).mono hd).trans_eq hr |>.antisymm
    ((R.res S B).rank_pos_of_live hi (hc (hd hi)))

lemma Blocked.carries (hx : R.Blocked B D S x) (hi : i ∈ D)
    (hs : R.Hits B x i) (hr : R.over (B \ D) S = 1) :
    S ⊆ R.cl (insert x (B \ D)) := by
  have hg := R.grow (hs.mono hi)
  have hh := R.over_add (B \ D) S
  change R (insert x ((B \ D) ∪ S)) = R ((B \ D) ∪ S) at hx
  rw [R.cl_sub_iff,insert_union]
  omega

lemma Blocked.full (hx : R.Blocked B D S x) (hB : R.Base B)
    (hc : C ⊆ (R.res S B).live) (hr : R.res S B C = 1) (hd : D ⊆ C)
    (hi : i ∈ D) (hs : R.Hits B x i) (hj : j ∈ D) : R.Hits B x j := by
  have hh := hx.carries hi hs (rank_on_class hB hc hr hd ⟨_,hi⟩)
  intro h
  have hm : B \ D ⊆ B \ {j} := diff_subset_diff_right (singleton_subset_iff.mpr hj)
  have hu : insert x (B \ D) ⊆ R.cl (B \ {j}) :=
    insert_subset_iff.mpr ⟨h,hm.trans (R.subset_cl _)⟩
  exact res_live_not_spanned hB (hc (hd hj))
    (hh.trans ((R.cl_mono hu).trans (R.cl_closed _).subset))

/-- A good triple in a rank-one class cannot have both of its first two
    positions blocked. Only the first window needs to lie in the class. -/
lemma Good.free (hg : R.Good B f i j k) (hB : R.Base B)
    (hc : C ⊆ (R.res S B).live) (hr : R.res S B C = 1)
    (hd : {i,j,k} ⊆ C) (hx : R.Hits B (f i) i) (hy : R.Hits B (f j) j)
    (hb : R.Blocked B {i,j,k} S (f i)) (hb' : R.Blocked B {j,k} S (f j)) : False := by
  have hs : {j,k} ⊆ ({i,j,k} : Set α) := subset_insert _ _
  have h₁ (z : α) (hz : z ∈ ({i,j,k} : Set α)) := hb.full hB hc hr hd (mem_insert _ _) hx hz
  have h₂ := hb'.full (j := k) hB hc hr (hs.trans hd) (mem_insert _ _) hy
  apply hg
  refine ⟨h₁ _ (by simp),h₁ _ (by simp),hy,h₂ (by simp),?_⟩
  have hu : (B \ {j,k}) ∪ {f i,f j} ⊆ R.cl ((B \ {j,k}) ∪ S) :=
    union_subset (subset_union_left.trans (R.subset_cl _))
      (pair_subset_iff.mpr ⟨hb.mono hs,hb'⟩)
  have hh := R.mono hu
  rw [R.cl_rank] at hh
  have h₃ := R.over_add (B \ {j,k}) {f i,f j}
  have h₄ := R.over_add (B \ {j,k}) S
  have h₅ := rank_on_class hB hc hr (hs.trans hd) ⟨j,by simp⟩
  omega

end Rank
end Rota.Delta
