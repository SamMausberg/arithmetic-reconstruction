import Arithmetic.Bases.Triangles.RotaTriangleSquare
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # A signed reference group of every positive even order -/

noncomputable section
namespace Rota.Triangle
open DihedralGroup Set

private def reflection {k : ℕ} : DihedralGroup k → Bool
  | r _ => false
  | sr _ => true

lemma signed_dihedral (k : ℕ) [NeZero k] : Signed (reflection (k:=k)) := by
  constructor
  · intro x y
    cases x <;> cases y <;> rfl
  · intro u q
    cases u <;> cases q <;> simp [reflection]
  · intro b
    rw [ncard_univ, Nat.card_eq_fintype_card, DihedralGroup.card]
    apply Nat.mul_le_mul_left
    have he : k = (univ : Set (ZMod k)).ncard := by rw [ncard_univ, Nat.card_eq_fintype_card, ZMod.card]
    refine he.trans_le ?_
    cases b
    · exact ncard_le_ncard_of_injOn sr (fun i _ => by simp [reflection])
        (fun i _ j _ h => sr.inj h)
    · exact ncard_le_ncard_of_injOn r (fun i _ => by simp [reflection])
        (fun i _ j _ h => r.inj h)

theorem exists_signed {n : ℕ} (hev : Even n) (hn : 0 < n) :
    ∃ (G : Type) (g : Group G) (f : Fintype G) (χ : G → Bool),
      @Fintype.card G f = n ∧ @Signed G g χ := by
  obtain ⟨k, rfl⟩ := hev
  have : NeZero k := ⟨by omega⟩
  exact ⟨DihedralGroup k, inferInstance, inferInstance, reflection,
    by rw [DihedralGroup.card, two_mul], signed_dihedral k⟩

end Rota.Triangle
