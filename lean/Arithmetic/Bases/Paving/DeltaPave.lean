import Arithmetic.Bases.Paving.DeltaPaveReady
import Arithmetic.Bases.Paving.DeltaPaveSupport

/-!
# A universal final row in paving matroids with bounded point multiplicity

There is a placement of the given n−1 rows that admits every final basis
of the fixed ambient matroid. The bound applies to occurrences of a point
in the given rows. There is no overlap condition on the last basis.
-/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} [Fintype ι] {n : ℕ} {M : Matroid α} {R : Rank α} {B : ι → Set α}

lemma Input.of_rare [Fintype α] (X : Input R B n)
    (rare : ∀ x, 10^26 * {i | x ∈ B i}.ncard ≤ n) :
    ∃ A : ι → Fin n → α, Proper B A ∧ Ready R A := by
  by_cases hi : Nonempty ι
  · obtain ⟨i⟩ := hi
    obtain ⟨x,hx⟩ := nonempty_of_ncard_ne_zero ((X.size i).trans_ne X.pos.ne')
    have hh := (ncard_pos (Set.toFinite {i | x ∈ B i})).mpr ⟨i,hx⟩
    exact X.ready ⟨(Nat.le_mul_of_pos_right _ hh).trans (rare _),
      fun x ↦ (Nat.le_div_iff_mul_le (by decide)).mpr (by rw [mul_comm]; exact rare x)⟩
  letI : IsEmpty ι := not_nonempty_iff.mp hi
  let A : ι → Fin n → α := fun i ↦ isEmptyElim i
  have hn : n = 1 := by simpa using X.rows.symm
  have hA : Proper B A := ⟨fun i ↦ isEmptyElim i,fun _ i ↦ isEmptyElim i⟩
  refine ⟨A,hA,?_⟩
  by_contra hb
  have hh : Injective (hyper R A) := fun i j _ ↦ Fin.ext (by omega)
  obtain ⟨J,_,hc,_⟩ := X.obstruction hA hh hb
  have ht := ncard_le_ncard (subset_univ J)
  rw [ncard_univ,Nat.card_fin] at ht
  omega

theorem universal (hr : M.eRank = ↑n) (hp : Paving M n)
    (hrows : Fintype.card ι + 1 = n) (hb : ∀ i, M.IsBase (B i))
    (rare : ∀ x, 10^26 * {i | x ∈ B i}.ncard ≤ n) :
    Universal M B n := by
  refine lift hr hp hrows hb ?_
  intro V _ _ _ X
  exact X.of_rare fun x ↦ rare x.val

end Rota.Delta.Pave
