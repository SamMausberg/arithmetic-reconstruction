import Arithmetic.Readers.StorageOrder
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The closed dimension formula. For the kernel A the dimension of the
observation is n - rank(A). The rank of the observations shared by
at least three readers is n - rank(deep A B D E).
-/
noncomputable section
open Module
namespace ExactStorage

section Geometry
variable {L : Type*} [Lattice L] (A B D E : L)

lemma near_meet : near A B D E ⊓ near B A D E = deep A B D E := by
  unfold near deep cross
  order

lemma near_join [IsModularLattice L] : near A B D E ⊔ near B A D E = cross A B D E := by
  apply le_antisymm
  · unfold near cross
    order
  · calc
      cross A B D E = A ⊔ B ⊔ near A B D E := (near_join_pair A B D E).symm
      _ ≤ _ := by unfold near cross; order

lemma cross_meet : cross A B D E ⊓ cross A D B E = near A B D E := by
  unfold cross near
  unfold cross
  order

lemma cross_join : cross A B D E ⊔ cross A D B E = A ⊔ B ⊔ D := by
  unfold cross
  order

end Geometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The pair rank modulo all deeper observations. -/
def share (A B D E : Submodule K V) := rd (cross A B D E) - rd (A ⊔ B)

/-- Dimension outside the span of all pair observations. -/
def priv (A B D E : Submodule K V) := rd (pool A B D E) - rd A

/-- Rank left at reader A after all triple observations are revealed. -/
def rest (A B D E : Submodule K V) := rd (near A B D E) - rd A

/-- Dependence of the three pair spaces incident to reader A. -/
def defect (A B D E : Submodule K V) :=
  share A B D E + share A D B E + share A E B D -
    (rd (near A B D E) - rd (pool A B D E))

def sixShares (A B D E : Submodule K V) :=
  share A B D E + share A D B E + share A E B D +
  share B D A E + share B E A D + share D E A B

def totalRest (A B D E : Submodule K V) :=
  rest A B D E + rest B A D E + rest D A B E + rest E A B D

def totalDefect (A B D E : Submodule K V) :=
  defect A B D E + defect B A D E + defect D A B E + defect E A B D

def largestDefect (A B D E : Submodule K V) :=
  max (max (defect A B D E) (defect B A D E)) (max (defect D A B E) (defect E A B D))

def base (A B D E : Submodule K V) :=
  dimV K V - rd (deep A B D E) + totalRest A B D E - sixShares A B D E

/-- The exact rate for four readers. -/
def fourRate (A B D E : Submodule K V) :=
  base A B D E + max (largestDefect A B D E) (totalDefect A B D E / 2)

variable (A B D E : Submodule K V)

lemma share12 : share A B D E = share B A D E := by
  unfold share; rw [cross_swap,sup_comm]

lemma share34 : share A B D E = share A B E D := by
  unfold share; rw [cross_tail]

lemma defect23 : defect A B D E = defect A D B E := by
  unfold defect
  rw [near23,pool23,share34 A E B D]
  ring

lemma defect34 : defect A B D E = defect A B E D := by
  unfold defect
  rw [near34,pool34,share34 A B D E]
  ring

lemma base12 : base A B D E = base B A D E := by
  unfold base totalRest rest sixShares
  rw [deep12,near23 D A B E,near23 E A B D,share12 A B D E,share34 D E A B]
  ring

lemma base23 : base A B D E = base A D B E := by
  unfold base totalRest rest sixShares
  rw [deep23,near23 A B D E,near34 E A B D,share34 A E B D,share12 B D A E]
  ring

lemma base34 : base A B D E = base A B E D := by
  unfold base totalRest rest sixShares
  rw [deep34,near34 A B D E,near34 B A D E,share34 A B D E,share12 D E A B]
  ring

/-- Base term in the alternate form using private dimensions. -/
lemma base_alt : base A B D E =
    dimV K V - rd (deep A B D E) +
      (priv A B D E + priv B A D E + priv D A B E + priv E A B D) +
      sixShares A B D E - totalDefect A B D E := by
  unfold base totalRest rest totalDefect defect priv sixShares
  rw [share12 B A D E, share12 D A B E, share12 D B A E, share12 E A B D,
    share12 E B A D, share12 E D A B]
  ring

variable [FiniteDimensional K V]

lemma rd_mono {A B : Submodule K V} (h : A ≤ B) : rd A ≤ rd B := by
  unfold rd
  exact_mod_cast Submodule.finrank_mono h

lemma rd_modular (A B : Submodule K V) : rd (A ⊔ B) + rd (A ⊓ B) = rd A + rd B := by
  unfold rd
  exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq A B

lemma rd_cross : rd (cross A B D E) =
    rd (near A B D E) + rd (near B A D E) - rd (deep A B D E) := by
  have p := rd_modular (near A B D E) (near B A D E)
  rw [near_meet,near_join] at p
  linarith only [p]

lemma rd_two_pairs : rd ((A ⊔ B) ⊓ (A ⊔ D)) =
    rd (near A B D E) - share A B D E - share A D B E := by
  have p := rd_modular (cross A B D E) (cross A D B E)
  rw [cross_meet, cross_join] at p
  have q := rd_modular (A ⊔ B) (A ⊔ D)
  rw [show A ⊔ B ⊔ (A ⊔ D) = A ⊔ B ⊔ D by order] at q
  unfold share
  linarith only [p,q]

lemma defect_last : defect A B D E =
    share A E B D - (rd ((A ⊔ B) ⊓ (A ⊔ D)) - rd (pool A B D E)) := by
  rw [rd_two_pairs A B D E]
  unfold defect
  ring

lemma defect_nonneg : 0 ≤ defect A B D E := by
  have p := rd_modular ((A ⊔ B) ⊓ (A ⊔ D)) (A ⊔ E)
  have q : (A ⊔ B) ⊓ (A ⊔ D) ⊔ (A ⊔ E) ≤ cross A E B D := by unfold cross; order
  rw [defect_last]
  unfold share pool
  linarith only [p, rd_mono q]

lemma defect_le : defect A B D E ≤ share A B D E := by
  rw [defect23, defect34 A D B E, defect_last A D E B]
  exact sub_le_self _ (sub_nonneg.mpr (rd_mono inf_le_left))

lemma share_nonneg : 0 ≤ share A B D E := sub_nonneg.mpr (rd_mono (pair_le_cross A B D E))

lemma rowPrice_eq : rowPrice A B D E = 3 * dimV K V + 3 * rd (near A B D E) +
    rd (near B A D E) + rd (near D A B E) + rd (near E A B D) -
    3 * rd (deep A B D E) + 6 * rd (pool A B D E) - 12 * rd A := by
  unfold rowPrice unitPrice
  rw [rd_cross A B D E,rd_cross A D B E,rd_cross A E B D,
    ←deep23 A B D E,←deep23 A B E D,←deep34 A B D E,
    ←near23 A B D E,←near23 A B E D,←near34 A B D E,
    ←pool23 A B D E,←pool23 A B E D,←pool34 A B D E]
  ring

lemma price_eq : price A B D E = 12 * base A B D E + 6 * totalDefect A B D E := by
  unfold price
  rw [rowPrice_eq A B D E, rowPrice_eq B A D E, rowPrice_eq D A B E, rowPrice_eq E A B D,
    ←deep12 A B D E,←deep12 A D B E,←deep23 A B D E,
    ←deep12 A E B D,←deep23 A B E D,←deep34 A B D E]
  unfold base totalRest rest totalDefect defect sixShares
  rw [share12 B A D E, share12 D A B E, share12 D B A E, share12 E A B D,
    share12 E B A D, share12 E D A B]
  simp only [near,cross,inf_left_comm,inf_comm,sup_left_comm,sup_comm]
  ring

lemma orderPrice_eq : orderPrice A B D E = base A B D E + defect E A B D := by
  unfold orderPrice
  rw [sup_comm B A,rd_two_pairs D A B E]
  have p := rd_cross A B D E
  unfold base totalRest rest sixShares defect
  rw [share12 E A B D,share12 E B A D,share12 E D A B,share12 D A B E,share12 D B A E]
  unfold share
  linarith only [p]

end ExactStorage
end
