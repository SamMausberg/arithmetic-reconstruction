import Arithmetic.Rank.Fittings.LinearWords

/-!
Each nontrivial defect is a transposition. The two erroneous triples use
distinct y letters and distinct z letters. Every exact triple has both
spare components zero, so the same coordinate suffices for both defects.
-/

namespace RankGap.Graph922.Cycle

open RankGap Letter

noncomputable section

variable (K : Type*) [Field K] {N : ℕ} (hn : 0 < N)

def op (N : ℕ) (l : Letter) := act K (word N l)

def product (N : ℕ) (t : Case) : DSpace K N ≃ₗ[K] DSpace K N :=
  (op K N (triple t).1).trans (op K N (triple t).2.1)

def delta (t : Case) :=
  diff K (leftEnd hn t) (rightEnd hn t) ∘ₗ (product K N t).toLinearMap

def eta (t : Case) := put K (leftEnd hn t) (rightEnd hn t)

def costate (t : Case) := (product K N t).symm.toLinearMap ∘ₗ eta K hn t

def debit (t : Case) :=
  -((op K N (triple t).2.1).symm.toLinearMap ∘ₗ eta K hn t)

def rowFix : Letter → K →ₗ[K] DSpace K N
  | D => debit K hn .tde
  | R => debit K hn .grf
  | _ => 0

def colFix : Letter → DSpace K N →ₗ[K] K
  | E => -delta K hn .tde
  | F => -delta K hn .grf
  | _ => 0

theorem operator_identity (t : Case) (x : DSpace K N) :
    op K N (triple t).2.2 x =
      product K N t x - eta K hn t (delta K hn t x) := by
  unfold op
  rw [deviation hn t, act_mul, swap_act, act_mul]
  rfl

theorem row_adjustment (t : Case) (x : DSpace K N) :
    rowFix K hn (triple t).2.1 (delta K hn t x) =
      - (op K N (triple t).2.1).symm (eta K hn t (delta K hn t x)) := by
  by_cases h : t = .tde
  · subst t; rfl
  by_cases g : t = .grf
  · subst t; rfl
  have zero : delta K hn t x = 0 := by
    simp [delta,regular hn h g,diff_same]
  rw [zero, map_zero, map_zero, map_zero, neg_zero]

theorem column_adjustment (t : Case) (x : DSpace K N) :
    costate K hn t (colFix K hn (triple t).2.2 x) =
      - (product K N t).symm (eta K hn t (delta K hn t x)) := by
  by_cases h : t = .tde
  · subst t
    change costate K hn .tde (-delta K hn .tde x) = _
    rw [map_neg]
    rfl
  by_cases g : t = .grf
  · subst t
    change costate K hn .grf (-delta K hn .grf x) = _
    rw [map_neg]
    rfl
  simp [costate,eta,regular hn h g, put_same]

def model : Model K (Fin N → K) where
  g := op K N
  refEq := act_one K N
  flipEq := act_flip K N
  rowFix := rowFix K hn
  colFix := colFix K hn
  f := delta K hn
  h := costate K hn
  diagonal := by
    intro t x
    change (product K N t).symm (op K N (triple t).2.2 x) +
      (product K N t).symm (eta K hn t (delta K hn t x)) = x
    rw [operator_identity K hn, map_sub, LinearEquiv.symm_apply_apply, sub_add_cancel]
  rowLaw := by
    intro t x
    rw [operator_identity K hn, row_adjustment, map_sub]
    simp only [product, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    abel
  colLaw := by
    intro t x
    change x - (product K N t).symm (op K N (triple t).2.2 x) +
      costate K hn t (colFix K hn (triple t).2.2 x) = 0
    rw [operator_identity K hn, column_adjustment, map_sub, LinearEquiv.symm_apply_apply]
    abel

end
end RankGap.Graph922.Cycle
