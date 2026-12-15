import Arithmetic.Rank.Circuits.TransferPacking

/-!
Shared objective spaces in arbitrary simple graphs. A private copy has
vertices α. Its independent objective vertices are indexed by ι and have
the same forbidden private neighbors, specified by test.
-/

namespace RankGap.Transfer

open Module

universe ua ui uk

variable {α : Type ua} {ι : Type ui} {K : Type uk} {J V W : Type*}
  [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

abbrev Joint (J α ι : Type*) := J × (α ⊕ ι)

def jointAdj (P : SimpleGraph α) (test : α → Prop) :
    Joint J α ι → Joint J α ι → Prop
  | (i,.inl a), (j,.inl b) => i = j ∧ P.Adj a b
  | (i,.inl a), (j,.inr _) => i = j ∧ ¬test a
  | (i,.inr _), (j,.inl a) => i = j ∧ ¬test a
  | (i,.inr _), (j,.inr _) => i ≠ j

def amplify (P : SimpleGraph α) (test : α → Prop) (ι J : Type*) :
    SimpleGraph (Joint J α ι) where
  Adj := jointAdj P test
  symm := by
    rintro ⟨i,a|a⟩ ⟨j,b|b⟩ h
    · exact ⟨h.1.symm,h.2.symm⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact ⟨h.1.symm,h.2⟩
    · exact Ne.symm h
  loopless := by
    rintro ⟨i,a|a⟩ h
    · exact P.loopless a h.2
    · exact h rfl

/-- Geometric lower bound to be supplied by the private construction. The
universe of W is that of its private principal column space and the universe
of U also includes the objective index type. -/
def Charge (P : SimpleGraph α) (test : α → Prop) (ι : Type ui) [Fintype ι]
    (K : Type uk) [Field K] (N base cost C : ℕ) : Prop :=
  ∀ {W : Type (max ua uk)} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (v : α → Vertex K (Fin N → K) W), Matches P v →
    base ≤ finrank K W ∧
    ∀ {U : Type (max ua ui uk)} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
      (Z : U →ₗ[K] W), Function.Injective Z →
      (∀ i, test i → ∀ x, (v i).L (Z x) = 0) →
      finrank K U + cost ≤ Fintype.card ι * N + C * (finrank K W - base)

namespace Joint

variable {P : SimpleGraph α} {test : α → Prop} {v : Joint J α ι → Vertex K V W}

def inside (v : Joint J α ι → Vertex K V W) (i : J) (a : α) := v (i,.inl a)
def extra (v : Joint J α ι → Vertex K V W) (i : J) (b : ι) := v (i,.inr b)

variable (fit : Matches (amplify P test ι J) v)
include fit

theorem private_fit (i : J) : Matches P (inside v i) := by
  intro a b ne bad
  exact fit (i,.inl a) (i,.inl b) (by simp [ne]) (fun h => bad h.2)

theorem cross {i j : J} (ij : i ≠ j) (a b : α) :
    (inside v i a).forbids (inside v j b) :=
  fit (i,.inl a) (j,.inl b) (by simp [ij]) (fun h => ij h.1)

theorem independent (j : J) (b c : ι) (bc : b ≠ c) :
    (extra v j b).forbids (extra v j c) :=
  fit (j,.inr b) (j,.inr c) (by simp [bc]) (fun h => h rfl)

theorem to_extra {i j : J} (a : α) (b : ι) (hit : i ≠ j ∨ test a) :
    (inside v i a).forbids (extra v j b) :=
  fit (i,.inl a) (j,.inr b) (by simp)
    (fun h => hit.elim (fun ne => ne h.1) h.2)

end Joint

end RankGap.Transfer
