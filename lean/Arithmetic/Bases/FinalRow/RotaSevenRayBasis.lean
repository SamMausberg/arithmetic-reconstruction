import Arithmetic.Bases.FinalRow.RotaSevenReplace

/-! A compressed column and covector that lie in corresponding dual directions. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

variable {A B C : Mat K} {p q : Perm} {i j k : Tri}

variable {x u y v : Vec K}

def dual (A : Mat K) (i : Tri) := (A⁻¹)ᵀ i

def Member (A : Mat K) (x u : Vec K) : Prop :=
  ∃ (i : Tri) (c d : K), c ≠ 0 ∧ d ≠ 0 ∧ x = c • A i ∧ u = d • dual A i

lemma nonzero_row (ha : A.det ≠ 0) (i : Tri) : A i ≠ 0 := by
  intro hi
  have he : (A * A⁻¹) i i = 0 := by
    change A i ⬝ᵥ dual A i = 0
    rw [hi,zero_dotProduct]
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_apply_eq] at he
  exact one_ne_zero he

lemma dual_ne (ha : A.det ≠ 0) (i : Tri) : dual A i ≠ 0 :=
  nonzero_row (A := (A⁻¹)ᵀ) (by rw [det_transpose]; exact inv_det ha) i

lemma dual_pair (ha : A.det ≠ 0) (i j : Tri) :
    A i ⬝ᵥ dual A j = if i = j then 1 else 0 := by
  change (A * A⁻¹) i j = _
  rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_apply]

theorem direction_unique (ha : A.det ≠ 0) (hx : x ≠ 0)
    {c d : K} (hi : x = c • A i) (hj : x = d • A j) : i = j := by
  by_contra hn
  have hc : c ≠ 0 := by
    intro he
    exact hx (by rw [hi,he,zero_smul])
  have ht : (c • A i) ⬝ᵥ dual A i = (d • A j) ⬝ᵥ dual A i :=
    congrArg (fun a => a ⬝ᵥ dual A i) (hi.symm.trans hj)
  rw [smul_dotProduct,smul_dotProduct,dual_pair ha,dual_pair ha,
    if_pos rfl,if_neg (Ne.symm hn),smul_eq_mul,smul_eq_mul,mul_one,mul_zero] at ht
  exact hc ht

theorem member_of_lines (ha : A.det ≠ 0) (hx : x ≠ 0) (hu : u ≠ 0)
    (h : ∀ i, A i ⬝ᵥ u ≠ 0 → ∃ c : K, x = c • A i) : Member A x u := by
  have hsome : ∃ i, A i ⬝ᵥ u ≠ 0 := by
    by_contra! hh
    exact hu (Block.det_kernel ha hh)
  obtain ⟨i,hi⟩ := hsome
  obtain ⟨c,hc⟩ := h i hi
  have hd (j : Tri) (hj : j ≠ i) : A j ⬝ᵥ u = 0 := by
    by_contra hn
    obtain ⟨d,he⟩ := h j hn
    exact hj (direction_unique ha hx he hc)
  refine ⟨i,c,_,?_,hi,hc,?_⟩
  · rintro rfl
    exact hx (by rw [hc,zero_smul])
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ha))
  funext j
  change A j ⬝ᵥ u = A j ⬝ᵥ ((A i ⬝ᵥ u) • dual A i)
  rw [dotProduct_smul,dual_pair ha]
  by_cases hj : j = i
  · subst j; simp
  rw [if_neg hj,smul_zero,hd j hj]

theorem Member.mixed (h : Member A x u) (g : Member B y v)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0) (hd : Bad A B) : u ⬝ᵥ y ≠ 0 := by
  obtain ⟨i,_,c,_,hc,_,rfl⟩ := h
  obtain ⟨j,d,_,hd',_,rfl,_⟩ := g
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,dotProduct_comm]
  exact mul_ne_zero hc (mul_ne_zero hd' (hd.swap.mixed hb ha j i))

theorem Member.rel (h : Member A x u) (g : Member A y v) (ha : A.det ≠ 0) :
    (u ⬝ᵥ y = 0 ∧ v ⬝ᵥ x = 0) ∨
      ∃ c d : K, c ≠ 0 ∧ d ≠ 0 ∧ y = c • x ∧ v = d • u := by
  obtain ⟨i,a,b,ha',hb,rfl,rfl⟩ := h
  obtain ⟨j,c,d,hc,hd,rfl,rfl⟩ := g
  by_cases hj : i = j
  · subst j
    exact Or.inr ⟨c/a,d/b,div_ne_zero hc ha',div_ne_zero hd hb,
      by rw [smul_smul,div_mul_cancel₀ _ ha'],by rw [smul_smul,div_mul_cancel₀ _ hb]⟩
  left
  constructor
  · rw [smul_dotProduct,dotProduct_smul,dotProduct_comm,dual_pair ha,if_neg (Ne.symm hj),
      smul_zero,smul_zero]
  rw [smul_dotProduct,dotProduct_smul,dotProduct_comm,dual_pair ha,if_neg hj,smul_zero,smul_zero]

end Rota.Seven
