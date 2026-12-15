import Arithmetic.Readers.StorageFormula

/-!
The four-reader converse. Each requested answer is a coset modulo its
kernel. A reader may use any partial certificate separating distinct
answers. The same lower bound also applies whenever the transcript
depends only on the answer, even with no length budget.
-/
noncomputable section
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype K] [Fintype V] [Fintype C]
variable {A B D E : Submodule K V} {s : V → C → K} {T U R S : V → C → Option K}

theorem Private.four_lower (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) :
    fourRate A B D E ≤ Fintype.card C := by
  have a := Q.order_bound J W P
  have b := P.order_bound J W Q
  have d := P.order_bound Q W J
  have e := P.order_bound Q J W
  rw [orderPrice_eq, ← base34 B D A E, ← base23 B A D E, ← base12 A B D E] at a
  rw [orderPrice_eq, ← base34 A D B E, ← base23 A B D E] at b
  rw [orderPrice_eq, ← base34 A B D E] at d
  rw [orderPrice_eq] at e
  have t := P.price_bound Q J W
  rw [price_eq] at t
  unfold fourRate largestDefect
  rw [←le_sub_iff_add_le', max_le_iff, max_le_iff, max_le_iff, max_le_iff]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,?_⟩
  · linarith only [a]
  · linarith only [b]
  · linarith only [d]
  · linarith only [e]
  · linarith only [t]

theorem Reader.four_lower (P : Reader A s T) (Q : Reader B s U)
    (J : Reader D s R) (W : Reader E s S) :
    ⌈fourRate A B D E⌉₊ ≤ Fintype.card C :=
  Nat.ceil_le.mpr (P.private.four_lower Q.private J.private W.private)

end ExactStorage
end
