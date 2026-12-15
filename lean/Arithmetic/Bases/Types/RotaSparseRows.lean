import Arithmetic.Bases.Types.RotaSparseSwap

/-!
# Partial rainbow packing under row bounds alone
-/
noncomputable section
namespace Rota.SparseRows
open Matroid Set Regular Partial
open scoped Classical
variable {α ι : Type*} {M : Matroid α} {c b : α → ι} {T : Set α}
  {j l : ι} {x y z : α} {t : ℕ}

private lemma absent (hx : b x = j) (hl : l ≠ j)
    (hd : Disjoint (rowsAt T c b j) (rowsAt T c b l)) (f : α) :
    Path.Absent (tag T c) (name b) f (tag T c x) (.inl l) := by
  intro v _ hv he
  have hvl := name_eq.mp hv
  by_cases ht : x ∈ T
  · obtain ⟨hv',eq⟩ := tag_left.mp (he.trans (tag_left.mpr ⟨ht,rfl⟩))
    exact Set.disjoint_left.mp hd (show c x ∈ rowsAt T c b j from ⟨x,⟨ht,hx⟩,rfl⟩)
      ⟨v,⟨hv',hvl⟩,eq⟩
  obtain ⟨_,e⟩ := tag_right.mp (he.trans (tag_right.mpr ⟨ht,rfl⟩))
  exact hl (hvl.symm.trans ((congrArg b e).trans hx))

variable [Fintype α]

lemma improve [DecidableEq α] [DecidableEq ι]
    (hx : x ∈ part T b j) (hz : z ∈ part T b j) (hxz : x ≠ z) (he : c x = c z)
    (hy : b y = l) (hl : l ≠ j) (hd : Disjoint (rowsAt T c b j) (rowsAt T c b l)) :
    score (tag T c) (name b) < score (tag T c) (name (b ∘ Equiv.swap x y)) := by
  have hx' : b x = j := hx.2
  have hxy : y ≠ x := fun e => hl (hy.symm.trans ((congrArg b e).trans hx'))
  have hd' : ∃ v, v ≠ x ∧ name b v = name b x ∧ tag T c v = tag T c x :=
    ⟨z,hxz.symm,congrArg Sum.inl ((show b z = j from hz.2).trans hx'.symm),
     (tag_left.mpr ⟨hz.1,he.symm⟩).trans (tag_left.mpr ⟨hx.1,rfl⟩).symm⟩
  have mov (v : α) (h : Equiv.swap x y v ≠ v) : v = x ∨ v = y := by
    by_contra! hn
    exact h (Equiv.swap_apply_of_ne_of_ne hn.1 hn.2)
  refine Path.score_gain (σ := Equiv.swap x y) hd' (by simpa using hxy) ?_ ?_
  · intro v hv
    rcases mov v hv with rfl | rfl
    · rw [Equiv.swap_apply_left,name,hy]
      exact absent hx' hl hd _
    rw [Equiv.swap_apply_right,name,hx']
    exact absent hy hl.symm hd.symm _
  intro v w hv hw ha _
  rcases mov v hv with rfl | rfl <;> rcases mov w hw with rfl | rfl
  · rfl
  · simp [name,hx',hy,hl] at ha
  · simp [name,hx',hy,hl.symm] at ha
  rfl

variable [Fintype ι]

theorem arrange (M : Matroid α) (c : α → ι) (T : Set α)
    (hrow : ∀ i, (part T c i).ncard ≤ t+1)
    (hw : 4*t*t ≤ Fintype.card ι+1)
    (start : ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧ loadCap T b t) :
    ∃ b : α → ι, (∀ j, M.IsBase (fiber b j)) ∧ loadCap T b t ∧
      ∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y := by
  let G := Finset.univ.filter (fun b : α → ι => (∀ j, M.IsBase (fiber b j)) ∧ loadCap T b t)
  have hn : G.Nonempty := by
    obtain ⟨b,hb⟩ := start
    exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
  let value (b : α → ι) := score (tag T c) (name b)
  obtain ⟨b,hbg,hmax⟩ := Finset.exists_max_image G value hn
  obtain ⟨hb,ht⟩ := (Finset.mem_filter.mp hbg).2
  refine ⟨b,hb,ht,?_⟩
  intro x hx z hz hcol he
  by_contra hxz
  have h₁ : x ∈ part T b (b x) := ⟨hx,rfl⟩
  have h₂ : z ∈ part T b (b x) := ⟨hz,hcol.symm⟩
  obtain ⟨l,hl,hcap,hd⟩ := neighbor hrow ht hw h₁ h₂ hxz he
  obtain ⟨y,hy,hb'⟩ := basis_swap hb rfl hl
  exact (improve h₁ h₂ hxz he hy hl hd).not_ge (hmax _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hb',load_swap ht h₁ hl hcap hy⟩))

end Rota.SparseRows

namespace Rota

theorem sparse_rows {α ι : Type*} [Fintype α] [Fintype ι]
    (M : Matroid α) (c : α → ι) (hc : ∀ i, M.IsBase (fiber c i)) (T : Set α)
    (t : ℕ) (hrow : ∀ i, {x ∈ T | c x = i}.ncard ≤ t+1) (hw : 4*t*t ≤ Fintype.card ι+1) :
    PartialPacking M c T := by
  obtain ⟨b,hb,_,h⟩ := SparseRows.arrange M c T hrow hw
    ⟨c,hc,fun i => (hrow i).trans (by omega)⟩
  exact ⟨b,hb,h⟩

end Rota
