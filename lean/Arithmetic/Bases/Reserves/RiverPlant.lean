import Arithmetic.Bases.Reserves.RiverMat
import Arithmetic.Bases.Arrays.RotaRegularMatch

/-! # Selecting and placing a nested family of quotient bases -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Module Submodule Pivot
open scoped Classical

variable {α ι V K : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Fintype α] [Fintype ι]
    {v : α → V} {c : α → ι} {D : ι → Set α} {T W : Submodule K V}
    {A X : ι → ι → α} {P : ι → ι → Prop} {n d k : ℕ}

structure Input (K : Type*) [DivisionRing K] [Module K V] [FiniteDimensional K V]
    (v : α → V) (c : α → ι) (n d : ℕ) : Prop where
  pos : 0 < d
  big : 24*d ≤ n
  dim : finrank K V = n
  rows : Fintype.card ι = n
  labels : ∀ i, (fiber c i).ncard = n
  spans : ∀ i, hull K v (fiber c i) = ⊤
  girth : ∀ S : Set α, S.ncard ≤ n-d → finrank K (hull K v S) = S.ncard

omit [Fintype α] in
lemma Input.someRow (h : Input K v c n d) : Nonempty ι :=
  Fintype.card_pos_iff.mp (by rw [h.rows]; have := h.pos; have := h.big; omega)

omit [Fintype α] in
lemma Input.full (h : Input K v c n d) : hull K v univ = ⊤ := by
  obtain ⟨i⟩ := h.someRow
  exact top_unique ((h.spans i).ge.trans (hull_mono v (subset_univ _)))

structure Selected (v : α → V) (c : α → ι) (T : Submodule K V) (D : ι → Set α) : Prop where
  row : ∀ i, D i ⊆ fiber c i
  quot : ∀ i, (proj v T).IsBase (D i)

omit [Fintype ι] in
lemma Selected.start (v : α → V) (c : α → ι) :
    Selected v c (⊤ : Submodule K V) (fun _ ↦ ∅) :=
  ⟨fun _ ↦ empty_subset _, fun _ ↦ proj_spanning_base (by simp) (Matroid.empty_indep _)⟩

lemma Selected.extend (h : Selected v c T D) (p : Input K v c n d) (hw : W ≤ T) :
    ∃ D' : ι → Set α, Selected v c W D' ∧ (∀ i, D i ⊆ D' i) := by
  have h' (i : ι) := proj_extend hw (h.quot i).indep
  choose D' hD' hsub using fun i ↦
    (h' i).subset_isBasis_of_subset (h.row i) (by simp)
  refine ⟨D',⟨fun i ↦ (hD' i).subset,fun i ↦ proj_spanning_base ?_ (hD' i).indep⟩,hsub⟩
  apply top_unique
  rw [← p.spans i]
  apply hull_le
  intro x hx
  apply (proj_closure _ _ _ _).mp
  rw [(hD' i).closure_eq_closure]
  exact (proj v W).mem_closure_of_mem hx (by simp)

lemma Selected.card (h : Selected v c T D) (p : Input K v c n d)
    (hk : finrank K T + k = n) (i : ι) : (D i).ncard = k := by
  have hh := proj_base_card (h.quot i) p.full
  rw [p.dim] at hh
  omega

def pins (A : ι → ι → α) (P : ι → ι → Prop) (j : ι) : Set α :=
  {x | ∃ i, P i j ∧ A i j = x}

structure Placed (v : α → V) (c : α → ι) (T : Submodule K V) (D : ι → Set α)
    (A : ι → ι → α) (P : ι → ι → Prop) (k : ℕ) : Prop where
  layout : Layout c A
  width : ∀ j, {i | P i j}.ncard ≤ k
  paid : ∀ i j, P i j → A i j ∈ D i
  basis : ∀ j, (proj v T).IsBase (pins A P j)

lemma Selected.place (h : Selected v c T D) (p : Input K v c n d)
    (hk : finrank K T + k = n) (hs : k ≤ 2*d) :
    ∃ A P, Placed v c T D A P k := by
  obtain ⟨i₀⟩ := p.someRow
  have hr : (proj v T).eRank = k :=
    (h.quot i₀).encard_eq_eRank.symm.trans
      ((Set.toFinite _).cast_ncard_eq.symm.trans (congrArg Nat.cast (h.card p hk i₀)))
  have hw : 4*k ≤ Fintype.card ι + 3 := by rw [p.rows]; have := p.big; omega
  obtain ⟨g,hg,-,hg'⟩ := Rota.width _ D h.quot k hr hw
  let a (i : ι) (x : D i) := g ⟨i,x⟩
  have ha (i : ι) : Function.Injective (a i) := by
    intro x y he
    have he' : (⟨i,x⟩ : Labels D) = ⟨i,y⟩ :=
      hg (g ⟨i,y⟩) (show ⟨i,x⟩ ∈ fiber g (g ⟨i,y⟩) from he)
        (show ⟨i,y⟩ ∈ fiber g (g ⟨i,y⟩) from rfl) rfl
    exact eq_of_heq (Sigma.mk.inj_iff.mp he').2
  obtain ⟨A,hA,hfix⟩ := layout_prescribed
    (fun i ↦ (p.labels i).trans p.rows.symm) h.row a ha
  let P (i j : ι) := ∃ z : D i, a i z = j
  have hf (j : ι) : (proj v T).IsBase (pins A P j) := by
    convert hg' j using 1
    ext x
    constructor
    · rintro ⟨i,⟨z,rfl⟩,rfl⟩
      exact ⟨⟨i,z⟩,rfl,(hfix i z).symm⟩
    · rintro ⟨⟨i,z⟩,hy,rfl⟩
      exact ⟨i,⟨z,hy⟩,by rw [← (show a i z = j from hy)]; exact hfix i z⟩
  refine ⟨A,P,hA,?_,?_,hf⟩
  · intro j
    have hh := proj_base_card (hf j) p.full
    rw [p.dim] at hh
    have hi : Set.InjOn (fun i ↦ A i j) {i | P i j} :=
      (layout_inj hA j).injOn
    rw [← Set.ncard_image_of_injOn hi]
    change (pins A P j).ncard ≤ k
    omega
  rintro i _ ⟨z,rfl⟩
  rw [hfix]
  exact z.property

end Rota.Girth.River
