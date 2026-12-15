import Arithmetic.Rank.Circuits.GateAxis
import Arithmetic.Rank.Profiles.RootCharge

/-!
# A primitive recursive bound on the required number of copies

The observation axes inject the output set into the axes. The diagonal
sheets for equation labels similarly contain every equation term once.
Thus a single count controls all three parameters of the error estimate.
-/
namespace RankUniversal.Graphs
open NCPoly RankGap.Decoder RankGap.Transfer

namespace GateData

def size (C : GateData) := (Encoder.names C).dedup.length

def budget (n H : ℕ) : ℕ :=
  let w := 2 * orientationCost
  let c := 4 * w + 2 * (n * w + 1)
  let e := n * (2 * c + w) + 2
  let s := 2 * (orientationCost + 1) + 3 * (c + 2 * e)
  n * s + 1 + H * ((1 + 4 * n) * e)

def copies (C : GateData) := budget (size C) C.2.2.2 + 1

def base (C : GateData) := copies C * (size C + 1)

section
open Primrec

theorem size_prim : Primrec size :=
  list_length.comp (PR.dedup.comp Encoder.names_prim)

theorem budget_prim : Primrec₂ budget := by
  apply Primrec₂.mk
  let w := 2 * orientationCost
  have n : Primrec (fun p : ℕ × ℕ => p.1) := fst
  have c := nat_add.comp (const (4*w))
    (nat_mul.comp (const 2) (nat_add.comp (nat_mul.comp n (const w)) (const 1)))
  have e := nat_add.comp
    (nat_mul.comp n (nat_add.comp (nat_mul.comp (const 2) c) (const w))) (const 2)
  have s := nat_add.comp (const (2 * (orientationCost + 1)))
    (nat_mul.comp (const 3) (nat_add.comp c (nat_mul.comp (const 2) e)))
  exact nat_add.comp (nat_add.comp (nat_mul.comp n s) (const 1))
    (nat_mul.comp snd
      (nat_mul.comp (nat_add.comp (const 1) (nat_mul.comp (const 4) n)) e))

theorem copies_prim : Primrec copies :=
  nat_add.comp (budget_prim.comp size_prim (snd.comp (snd.comp snd))) (const 1)

theorem base_primitive : Primrec base :=
  nat_mul.comp copies_prim (nat_add.comp size_prim (const 1))

end
end GateData

namespace Encodes
variable {Γ E σ : Type*} {C : GateData} {P : Gates Γ E σ} (h : Encodes C P)

def diagonal (P : Gates Γ E σ) (p : Σ a, Fin (P.equation a).length) : Layout.Axis P :=
  .inl (.inr (.inl ⟨.inr (.inl p.1),.inr (.inl p.1),p.2⟩))

theorem diagonal_inj (P : Gates Γ E σ) : Function.Injective (diagonal P) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ e
  have hu := congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj (Sum.inl.inj e)))
  have he : a = b := Sum.inl.inj (Sum.inr.inj hu)
  subst b
  have hi : i = j := by simpa [diagonal] using e
  rw [hi]

variable [Fintype Γ] [Fintype E] [Fintype σ]

theorem term_bound (P : Gates Γ E σ) :
    (∑ a, (P.equation a).length) ≤ Fintype.card (Layout.Axis P) := by
  simpa only [Fintype.card_sigma,Fintype.card_fin] using
    Fintype.card_le_of_injective _ (diagonal_inj P)

include h

theorem size_eq : GateData.size C = Fintype.card (Layout.Axis P) :=
  (h.listsNames.card h.name_inj).symm

theorem base_eq :
    GateData.base C = GateData.copies C * Fintype.card (Option (Layout.Axis P)) := by
  rw [GateData.base,h.size_eq,Fintype.card_option]

theorem copies_bound : Layout.error P C.2.2.2 1 < GateData.copies C := by
  rw [GateData.copies,h.size_eq]
  apply Nat.lt_succ_of_le
  have hσ := Fintype.card_le_of_injective _ (Layout.board P).spot_inj
  have ht := term_bound P
  simp only [Layout.error,Layout.gateCost,readError,spotError,edgeError,cellError,
    hubError,wireError,GateData.budget,Nat.mul_one]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hσ) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)))

end Encodes
end RankUniversal.Graphs
