import Arithmetic.Bases.Prefix.DeltaFiveLayout

/-! Two of three residual rows can be assigned independently to any
    chosen lift, provided the other two rows retain their two options. -/
noncomputable section
open Set Function
namespace Rota.Delta.Five

def Flexible (a : I → I) (i : I) : Prop :=
  ∀ t, ∃ e : Equiv.Perm I, e i = t ∧ ∀ j, j ≠ i → e j = j ∨ e j = a j

abbrev FlexTest (a : I → I) (i : I) :=
  ∀ t : I, ∃ x y z : I, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    ![x,y,z] i = t ∧ ∀ j : I, j ≠ i → ![x,y,z] j = j ∨ ![x,y,z] j = a j

set_option maxHeartbeats 1000000 in
private lemma choose_two :
    ∀ x y z : I, x ≠ 0 → y ≠ 1 → z ≠ 2 →
    ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      FlexTest ![x,y,z] i ∧ FlexTest ![x,y,z] j := by
  decide +kernel

lemma flexible_of_test {a : I → I} {i : I} (h : FlexTest a i) : Flexible a i := by
  intro t
  obtain ⟨x,y,z,hxy,hxz,hyz,he,hh⟩ := h t
  have hin : Injective ![x,y,z] := fun _ _ eq ↦
    (triple_bij hxy hxz hyz).injOn (mem_univ _) (mem_univ _) eq
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hin),he,hh⟩

lemma two_flexible (a : I → I) (ha : ∀ i, a i ≠ i) :
    ∃ i j k : I, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ Flexible a i ∧ Flexible a j := by
  obtain ⟨i,j,k,hij,hik,hjk,hi,hj⟩ := choose_two _ _ _ (ha 0) (ha 1) (ha 2)
  have he : ![a 0,a 1,a 2] = a := by funext t; fin_cases t <;> rfl
  rw [he] at hi hj
  exact ⟨i,j,k,hij,hik,hjk,flexible_of_test hi,flexible_of_test hj⟩

end Rota.Delta.Five
