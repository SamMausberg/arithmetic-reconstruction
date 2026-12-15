import Arithmetic.Bases.Reserves.RiverProjection

/-! # Paying for old labels once, independently of their positions -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {D : ι → Set α} {T W : Submodule K V}
    {A X Y : ι → ι → α} {P : ι → ι → Prop} {n d k b : ℕ}
    {i j l : ι} {U U' : Set ι} {Q : Set α} {M : Matroid α}

def paid (D : ι → Set α) : Set α := ⋃ i, D i

omit [Fintype α] [Fintype ι] in
lemma paid_mono {D' : ι → Set α} (h : ∀ i, D i ⊆ D' i) :
    paid D ⊆ paid D' := iUnion_mono h

lemma Selected.paid_bound (h : Selected v c T D) (p : Input K v c n d)
    (ht : finrank K T + k = n) : (paid D).ncard ≤ k*n := by
  rw [Regular.count_all _ c]
  have hsub (i : ι) : Regular.part (paid D) c i ⊆ D i := by
    rintro x ⟨hx,hi⟩
    obtain ⟨r,hr⟩ := mem_iUnion.mp hx
    have hri : r = i := (show c x = r from h.row r hr).symm.trans hi
    exact hri ▸ hr
  calc
    _ ≤ ∑ _i : ι, k := Finset.sum_le_sum fun i _ ↦
      (ncard_le_ncard (hsub i)).trans_eq (h.card p ht i)
    _ = k*n := by simp [p.rows,Nat.mul_comm]

/-- The reference labels in marked columns and in tested positions. -/
def charge (M : Matroid α) (c : α → ι) (A : ι → ι → α) (P : ι → ι → Prop)
    (X : ι → ι → α) (U : Set ι) : Set α :=
  (fun p : ι × ι ↦ X p.2 p.1) '' {p | p.1 ∈ U ∨ p.2 ∈ tests M c A P X U p.1}

omit [Fintype α] in
lemma charge_mono (h : U ⊆ U') : charge M c A P X U ⊆ charge M c A P X U' := by
  apply image_mono
  rintro ⟨j,i⟩ (hj|⟨Y,l,hY,hi⟩)
  · exact Or.inl (h hj)
  exact Or.inr ⟨Y,l,hY.mono h,hi⟩

omit [Fintype α] in
lemma charge_bound (hι : Fintype.card ι = n) (hc : ∀ j ∉ U,
    (tests M c A P X U j).ncard ≤ b) :
    (charge M c A P X U).ncard ≤ (U.ncard+b)*n := by
  let R (j i : ι) := j ∈ U ∨ i ∈ tests M c A P X U j
  refine le_trans Set.ncard_image_le ?_
  change {p : ι × ι | R p.1 p.2}.ncard ≤ _
  rw [count_prod R]
  calc
    _ ≤ ∑ j, ((if j ∈ U then 1 else 0)*n+b) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j ∈ U
      · simp [R,hj,ncard_univ,Nat.card_eq_fintype_card,hι]
      simpa [R,hj] using hc j hj
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Pivot.count_sum U]
      simp [hι,Nat.mul_add,Nat.mul_comm]

def exceptRows (M : Matroid α) (P : ι → ι → Prop) (Y : ι → ι → α) (j : ι) : Set ι :=
  {i | ¬ active M Y j i} ∪ {i | P i j}

lemma Witness.exceptions (h : Witness M c A P X U Y j) (s : Space M P n d k) :
    (exceptRows M P Y j).ncard + 1 ≤ d+k := by
  have ht := Set.ncard_union_le {i | ¬ active M Y j i} {i | P i j}
  have := s.inactive h.best.layout h.bad
  have := s.freeze j
  unfold exceptRows
  omega

/-- Every surviving label of a nonexceptional row is in the witness flat. -/
lemma Witness.covers (h : Witness (original K v) c A P X U Y j)
    (a : Placed v c T D A P k) (hx : Best (original K v) c A P X)
    {x : α} (he : c x ∉ exceptRows (original K v) P Y j)
    (hd : x ∉ paid D) (hq : x ∉ charge (original K v) c A P X U) :
    v x ∈ hull K v (col Y j) := by
  obtain ⟨⟨i,l⟩,hl⟩ := hx.layout.1.2 x
  change X i l = x at hl
  subst x
  rw [hx.layout.2 i l] at he
  have hlu : l ∉ U := fun hz ↦ hq ⟨(l,i),Or.inl hz,rfl⟩
  have hpl : ¬ P i l := by
    intro hz
    apply hd
    rw [hx.fixed i l hz]
    exact mem_iUnion.mpr ⟨i,a.paid i l hz⟩
  rw [← original_span]
  by_contra hn
  have ha : active (original K v) Y j i := by
    by_contra hz
    exact he (Or.inl hz)
  have hi : i ∈ outside (original K v) P Y j l :=
    ⟨ha,by rw [h.untouched l hlu]; exact hn,fun hz ↦ he (Or.inr hz),hpl⟩
  exact hq ⟨(l,i),Or.inr ⟨Y,j,h,hi⟩,rfl⟩

end Rota.Girth.River
