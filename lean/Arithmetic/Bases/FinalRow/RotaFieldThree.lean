import Arithmetic.Bases.Prefix.DeltaEnd
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-! The rank-three theorem in matrix coordinates. Apply the abstract
    rank-three argument on the nine labelled occurrences. -/
open Set Function Matrix Module
noncomputable section
namespace Rota

variable {K : Type*} [Field K]
namespace FieldThree

open Delta

abbrev I := Fin 3
abbrev V (K : Type*) := I → K
abbrev M (K : Type*) := Matrix I I K
abbrev Cell := I × I

def rank (v : Cell → V K) : Rank Cell where
  val S := finrank K (Submodule.span K (v '' S))
  mono := fun _ _ h ↦ Submodule.finrank_mono (Submodule.span_mono (image_mono h))
  sub S T := by
    rw [image_union,Submodule.span_union,add_comm]
    have hh : Submodule.span K (v '' (S ∩ T)) ≤
        Submodule.span K (v '' S) ⊓ Submodule.span K (v '' T) :=
      le_inf (Submodule.span_mono (image_mono inter_subset_left))
        (Submodule.span_mono (image_mono inter_subset_right))
    exact (Nat.add_le_add_left (Submodule.finrank_mono hh) _).trans_eq
      (Submodule.finrank_sup_add_finrank_inf_eq _ _)
  cap S := by
    classical
    have hf := (Set.toFinite S).image v
    have h := finrank_span_finset_le_card (R := K) hf.toFinset
    rw [← ncard_coe_finset,hf.coe_toFinset] at h
    exact h.trans ncard_image_le

def row (i : I) : I → Cell := fun j ↦ (i,j)

lemma det_iff (A : M K) :
    A.det ≠ 0 ↔ finrank K (Submodule.span K (range A.row)) = 3 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit,linearIndependent_iff_card_eq_finrank_span,
    Fintype.card_fin,eq_comm]
  rfl

lemma is_base (v : Cell → V K) (i : I) (A : M K)
    (hv : ∀ j, v (row i j) = Aᵀ j) (ha : A.det ≠ 0) :
    (rank v).Base (range (row i)) ∧ rank v univ = 3 := by
  have he : v '' range (row i) = range Aᵀ.row := by
    rw [← range_comp]
    exact congrArg range (funext hv)
  have ht : Aᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have h₁ : rank v (range (row i)) = 3 := by
    change finrank K (Submodule.span K (v '' range (row i))) = 3
    rw [he]; exact (det_iff _).mp ht
  have h₂ : rank v univ ≤ 3 := by
    have hh := (Submodule.span K (v '' univ)).finrank_le
    rw [finrank_pi,Fintype.card_fin] at hh
    exact hh
  have h₃ := (rank v).max (range (row i))
  have h₄ : Injective (row i) := fun _ _ h ↦ congrArg Prod.snd h
  have h₅ := ncard_range_of_injective h₄
  rw [Nat.card_fin] at h₅
  exact ⟨⟨by omega,by omega⟩,by omega⟩

lemma as_perm (i : I) (f : I → Cell) (hf : range f = range (row i)) :
    ∃ p : Equiv.Perm I, ∀ j, f j = row i (p j) := by
  have hs : Surjective (Prod.snd ∘ f) := by
    intro j
    obtain ⟨k,hk⟩ := hf.symm.subset (mem_range_self (f:=row i) j)
    exact ⟨k,congrArg Prod.snd hk⟩
  refine ⟨Equiv.ofBijective _ (hs.bijective_of_nat_card_le (le_refl _)),?_⟩
  intro j
  obtain ⟨k,hk⟩ := hf.subset (mem_range_self j)
  change f j = row i (f j).2
  rw [← hk]
  rfl

lemma tri_det (v : Cell → V K) (a b c : Cell) (h : rank v {a,b,c} = 3) :
    (Matrix.of ![v a,v b,v c]).det ≠ 0 := by
  have he : range (Matrix.of ![v a,v b,v c]).row = v '' {a,b,c} := by
    rw [image_insert_eq,image_pair]
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (h | h | h)
      · exact ⟨0,Eq.symm h⟩
      · exact ⟨1,Eq.symm h⟩
      · exact ⟨2,(mem_singleton_iff.mp h).symm⟩
  apply (det_iff _).mpr
  rw [he]
  exact h

end FieldThree

open FieldThree in
theorem three (X Y Z : Matrix (Fin 3) (Fin 3) K)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hz : Z.det ≠ 0) :
    ∃ p q r : Equiv.Perm (Fin 3), ∀ i, (Matrix.of ![Xᵀ (p i),Yᵀ (q i),Zᵀ (r i)]).det ≠ 0 := by
  let v (x : Cell) : V K := ![Xᵀ,Yᵀ,Zᵀ] x.1 x.2
  obtain ⟨hX,hn⟩ := is_base v 0 X (fun _ ↦ rfl) hx
  have hY := (is_base v 1 Y (fun _ ↦ rfl) hy).1
  have hZ := (is_base v 2 Z (fun _ ↦ rfl) hz).1
  have ht := (rank v).rank_three hn hX hY hZ
  obtain ⟨s,t,hs,ht,h⟩ := Delta.Rank.Three.arrange (rank v) ht (hX.1.trans hn)
  obtain ⟨q,hq⟩ := as_perm _ _ hs
  obtain ⟨r,hr⟩ := as_perm _ _ ht
  refine ⟨Equiv.refl _,q,r,?_⟩
  intro i
  have hh := h i
  rw [hq,hr] at hh
  have he := tri_det v (row 0 i) (row 1 (q i)) (row 2 (r i)) hh
  rw [show v (row 0 i) = Xᵀ i from rfl,show v (row 1 (q i)) = Yᵀ (q i) from rfl,
    show v (row 2 (r i)) = Zᵀ (r i) from rfl] at he
  exact he

end Rota
