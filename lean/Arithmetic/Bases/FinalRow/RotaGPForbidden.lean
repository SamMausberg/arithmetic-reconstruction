import Arithmetic.Bases.FinalRow.RotaGPIncidence

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

/-! A transversal to three fixed pairs cannot simultaneously meet two
    different pair spans from a fourth triple. -/

lemma forbidden_pairs {A B P : Flat K} {x y z : Vec K}
    (hA : finrank K A ≤ 2) (hB : finrank K B ≤ 2) (hP : finrank K P ≤ 2)
    (hp : P ≤ A ⊔ B) (hpa : ¬ Disjoint P A)
    (ht : A ⊔ span K {x,y} ⊔ span K {z} = ⊤)
    (ht' : A ⊔ B ⊔ span K {x} = ⊤)
    (hy : ¬ Disjoint P (span K {x,y})) (hz : ¬ Disjoint P (span K {x,z})) :
    False := by
  let Y := span K {x,y}
  let Z := span K {x,z}
  let X := span K {x}
  have h1 := split_ranks hA (rank_pair_le x y) (span_single_bound z) ht
  have h2 := split_ranks hA hB (span_single_bound x) ht'
  have hsum : Y ⊔ Z = Y ⊔ span K {z} := by
    have e : Z = X ⊔ span K {z} := span_insert _ _
    rw [e,← sup_assoc, sup_eq_left.2 ((span_singleton_le_iff_mem _ _).2 left_span)]
  have hr : finrank K (Y ⊔ Z : Flat K) = 3 := hsum.symm ▸ h1.2.2.2.2.1
  have he : X = Y ⊓ Z := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact le_inf ((span_singleton_le_iff_mem _ _).2 left_span)
        ((span_singleton_le_iff_mem _ _).2 left_span)
    have hrx : finrank K X = 1 := h2.2.2.2.2.2
    have hry : finrank K Y ≤ 2 := rank_pair_le x y
    have hrz : finrank K Z ≤ 2 := rank_pair_le x z
    have := Submodule.finrank_sup_add_finrank_inf_eq Y Z
    omega
  have hd : Disjoint P (Y ⊓ Z) := by
    rw [← he]
    exact h2.2.2.1.mono hp le_rfl
  have hle := plane_le hP hy hz (lift_disjoint hd)
  have hf : Disjoint A (Y ⊔ Z) := by
    rw [hsum]; exact h1.2.2.2.1
  exact hpa (hf.symm.mono hle le_rfl)

private lemma inject_five {β : Type*} {i j k : Row} {u v x y z : β}
    (hij : i ≠ j) (hik : i ≠ k) (hu : u ≠ v) (hx : x ≠ y)
    (hj : j ≠ k ∨ x ≠ z ∧ y ≠ z) :
    Function.Injective ![(i,u),(i,v),(j,x),(j,y),(k,z)] := by
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> grind

lemma General.five {β : Type*} {m : Row → β → Vec K} (h : General m)
    {i j k : Row} {u v x y z : β}
    (hij : i ≠ j) (hik : i ≠ k) (hu : u ≠ v) (hx : x ≠ y)
    (hj : j ≠ k ∨ x ≠ z ∧ y ≠ z) :
    span K {m i u,m i v} ⊔ span K {m j x,m j y} ⊔ span K {m k z} = ⊤ := by
  apply five_span
  convert h _ (inject_five hij hik hu hx hj) using 1
  funext a
  fin_cases a <;> rfl

end Rota.Field5.GP
