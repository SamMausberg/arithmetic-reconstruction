import Arithmetic.Arrangements.Orbits.CommuteGroup

/-! Commutative local algebras and abelian groups. -/
noncomputable section
namespace Orbit.Radical
open Virtual RankLoop
variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] {s : RankHom.Code}

def Relations {R : Type} [Ring R] (M : Pair D R) : Prop :=
  (∀ i j, M i * M j = M j * M i) ∧ (∀ i j l, M i * M j * M l = 0)

theorem relations (R : Type) [Ring R] (A : Fin 3 → Matrix D D R) :
    Relations (encode A) := ⟨commute A,cube A⟩

theorem separation (h : RankHom.Dominates K s) (v : ¬Stable K s) :
    let M := encode (RankHom.cast K (RankHom.first s))
    let N := encode (RankHom.cast K (RankHom.second s))
    Gap M N ∧ Gap (up M) (up N) := by
  intro M N
  have ho : Order M N := forward h
  obtain ⟨z,hz⟩ := inactive K (Fin s.1) (Fin s.1)
  have hm : cl (matrixRep (pull M)) =
      cl (matrixRep (coeff K s.1 s.2.1)) + z := by rw [coeff_cast]; exact hz _
  have hn : cl (matrixRep (pull N)) =
      cl (matrixRep (coeff K s.1 s.2.2)) + z := by rw [coeff_cast]; exact hz _
  refine ⟨⟨ho,Words.monotone ho,fun g => v (stable_of (z := z) recovery hm hn g)⟩,
    ⟨translated ho,Words.monotone (translated ho),fun g => v
      (stable_of (z := z) upRecovery ?_ ?_ g)⟩⟩
  · change cl (matrixRep (pull (down (up M)))) = _
    rw [down_up]; exact hm
  · change cl (matrixRep (pull (down (up N)))) = _
    rw [down_up]; exact hn

theorem up_binary (n : ℕ) (S : RankHom.Support) :
    Binary (up (encode (RankHom.decode n S))) := by
  intro i a b
  rw [up,Matrix.add_apply]
  by_cases he : a = b
  · subst b
    right
    rcases a with ⟨j,u⟩|v
    · by_cases h : j = 0
      · simp [encode,h,Ne.symm (Fin.succ_ne_zero i)]
      · simp [encode,h]
    · simp [encode]
  · rw [Matrix.one_apply_ne he,add_zero]
    exact binary n S _ _ _

def GroupLaws (M : Pair D ℤ) : Prop :=
  (∀ i j, M i * M j = M j * M i) ∧
    (∀ (F : Type) [Field F] (p m : ℕ) [Fact p.Prime] [CharP F p], 3 ≤ p^m →
      ∀ i, (RankHom.cast F M i)^(p^m) = 1)

theorem groupLaws (A : Fin 3 → Matrix D D ℤ) : GroupLaws (up (encode A)) := by
  refine ⟨abelian (commute A),?_⟩
  intro F _ p m _ _ hm i
  rw [cast_up,cast]
  exact finite_order (cube _) p m hm i

theorem commuting :
    ∃ (D : Type) (_ : Fintype D) (_ : DecidableEq D) (M N : Pair D ℤ),
      Binary M ∧ Binary N ∧ Relations M ∧ Relations N ∧ UniversalGap M N ∧
      Binary (up M) ∧ Binary (up N) ∧ GroupLaws (up M) ∧ GroupLaws (up N) ∧
      UniversalGap (up M) (up N) := by
  obtain ⟨s,ho,_,hv⟩ := Virtual.all_fields.{0,0}
  refine ⟨Layer (Fin s.1) (Fin s.1),inferInstance,inferInstance,
    encode (RankHom.first s),encode (RankHom.second s),binary _ _,binary _ _,
    relations _ _,relations _ _,?_,up_binary _ _,up_binary _ _,groupLaws _,groupLaws _,?_⟩
  · intro F _
    rw [cast,cast]
    exact (separation (ho F) (hv F)).1
  · intro F _
    rw [cast_up,cast_up,cast,cast]
    exact (separation (ho F) (hv F)).2

end Orbit.Radical
