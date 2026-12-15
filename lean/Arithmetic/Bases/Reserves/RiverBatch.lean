import Arithmetic.Bases.Reserves.RiverCount

/-! # Adding cuts within one placement, and restarting with nested labels -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {D : ι → Set α} {T W : Submodule K V}
    {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d k b : ℕ}
    {i j l : ι} {U U' : Set ι} {Q : Set α} {e : ι → ℕ}

/-- The previous charges and the nested row seeds are counted separately. -/
structure Stage (v : α → V) (c : α → ι) (T : Submodule K V) (D : ι → Set α)
    (Q : Set α) (n d k : ℕ) : Prop where
  dim : finrank K T + k = n
  short : k ≤ 2*d
  select : Selected v c T D
  cost : Q.ncard ≤ 2*k*n
  profile : ∃ e, Budget d k e ∧ Profile v c (Q ∪ paid D) T e

/-- The extra b tests are built before the next global rearrangement. -/
structure Batch (v : α → V) (c : α → ι) (T : Submodule K V) (D : ι → Set α)
    (Q : Set α) (A : ι → ι → α) (P : ι → ι → Prop) (X : ι → ι → α)
    (d k b : ℕ) : Type _ where
  W : Submodule K V
  U : Set ι
  e : ι → ℕ
  le : W ≤ T
  loss : finrank K W + b = finrank K T
  size : k+b ≤ 2*d+1
  positive : 0 < b
  marks : U.ncard ≤ b
  budget : Budget d (k+b) e
  profile : Profile v c (guard (original K v) c Q D A P X U) W e

lemma Stage.start (p : Input K v c n d) :
    Stage v c (⊤ : Submodule K V) (fun _ ↦ ∅) ∅ n d 0 := by
  refine ⟨by rw [finrank_top,p.dim,Nat.add_zero],Nat.zero_le _, Selected.start _ _,
    by simp,fun _ ↦ 0,by simp [Budget],?_⟩
  intro i j
  rw [dimAt,top_sup_eq,Nat.add_zero,Nat.add_zero]

lemma Stage.begin_batch (h : Stage v c T D Q n d k)
    (p : Input K v c n d) (a : Placed v c T D A P k)
    (hx : Best (original K v) c A P X) (hj : ¬ (original K v).IsBase (col X j)) :
    Nonempty (Batch v c T D Q A P X d k 1) := by
  obtain ⟨e,he,hp⟩ := h.profile
  have hh : Witness (original K v) c A P X {j} X j :=
    ⟨hx,mem_singleton j,hj,fun _ _ _ ↦ rfl⟩
  have hsub : Q ∪ paid D ⊆ guard (original K v) c Q D A P X {j} :=
    union_subset_union subset_union_left Subset.rfl
  obtain ⟨W,e',hw,hw',hp',he'⟩ := hh.profile a hx (a.space p h.short) le_rfl
    (hp.mono hsub) he (a.escapes p h.short hx hj)
  exact ⟨W,{j},e',hw,hw',by have := h.short; omega,by decide,
    (ncard_singleton j).le,he',hp'⟩

namespace Batch

variable (B : Batch v c T D Q A P X d k b)

lemma extend (h : Stage v c T D Q n d k) (p : Input K v c n d)
    (a : Placed v c T D A P k) (hx : Best (original K v) c A P X)
    (hsize : k+b ≤ 2*d) (hl : l ∉ B.U)
    (hi : i ∈ tests (original K v) c A P X B.U l)
    (hnew : ¬ B.W ≤ hull K v (rest X l i)) :
    Nonempty (Batch v c T D Q A P X d k (b+1)) := by
  obtain ⟨Y,j,hy,ho⟩ := hi
  have hs := a.space p h.short
  have hh := hy.next hs ho
  have he : ¬ B.W ≤ hull K v (col (turn Y i j l) l) := by
    intro hle
    apply hnew
    apply hle.trans
    apply hull_le
    intro x hmem
    apply (original_span _ _ _ _).mp
    have hcl : x ∈ (original K v).closure (col (turn Y i j l) l) :=
      (original K v).mem_closure_of_mem hmem (by simp [original])
    rw [(hs.transfer hy.best ho).span,hy.face_eq hl] at hcl
    exact hcl
  have hmono := B.profile.mono (guard_mono (Set.subset_insert l B.U))
  obtain ⟨W',e',hw,hw',hp',he'⟩ := hh.profile a hx hs (Nat.le_add_right _ _)
    hmono B.budget he
  have hb := B.loss
  have hm := B.marks
  exact ⟨W',insert l B.U,e',hw.trans B.le,by omega,by omega,by omega,
    (ncard_insert_le _ _).trans (by omega),by rwa [← Nat.add_assoc],
    hp'⟩

include B in
lemma short (h : Stage v c T D Q n d k) (p : Input K v c n d)
    (a : Placed v c T D A P k) (hx : Best (original K v) c A P X) :
    k+b ≤ 2*d := by
  by_contra! hn
  have he : k+b = 2*d+1 := by have := B.size; omega
  have hd : finrank K B.W + (2*d+1) = n := by
    have := h.dim
    have := B.loss
    omega
  have hq : (guard (original K v) c Q D A P X B.U).ncard ≤ (8*d+1)*n := by
    have hm : B.U.ncard ≤ 2*d+1 := B.marks.trans (by omega)
    have hc := charge_bound p.rows
      (fun l hl ↦ (a.space p h.short).test_bound (A:=A) hx.layout hm (k:=l) hl)
    have ht := union_bound (union_bound h.cost hc) (h.select.paid_bound p h.dim)
    refine ht.trans ?_
    rw [← Nat.add_mul,← Nat.add_mul]
    exact Nat.mul_le_mul_right n (by have := h.short; have := B.marks; omega)
  have hb := B.budget
  rw [he] at hb
  exact impossible p hd hq hb B.profile

lemma restart (h : Stage v c T D Q n d k) (p : Input K v c n d)
    (a : Placed v c T D A P k) (hx : Best (original K v) c A P X)
    (hstop : ¬ Nonempty (Batch v c T D Q A P X d k (b+1))) :
    ∃ D' Q', Stage v c B.W D' Q' n d (k+b) := by
  have hsize := B.short h p a hx
  have hcl (l : ι) (hl : l ∉ B.U) : ∀ i ∈ tests (original K v) c A P X B.U l,
      B.W ≤ hull K v (rest X l i) := by
    intro i hi
    exact by_contra fun hn ↦ hstop (B.extend h p a hx hsize hl hi hn)
  have hc := charge_bound p.rows fun l hl ↦
    a.sharp p h.short hx B.le B.loss hl (hcl l hl)
  obtain ⟨D',hs,hD'⟩ := h.select.extend p B.le
  refine ⟨D',Q ∪ charge (original K v) c A P X B.U,
    by have := h.dim; have := B.loss; omega,hsize,hs,?_,B.e,B.budget,?_⟩
  · refine (union_bound h.cost hc).trans ?_
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right n (by have := B.marks; omega)
  exact B.profile.mono (union_subset_union Subset.rfl (paid_mono hD'))

end Batch
end Rota.Girth.River
