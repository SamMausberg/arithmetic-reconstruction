import Arithmetic.Rank.Operators.RankLinearWrite

/-!
Duplicate the whole output so the leading term is an integer and the
coefficient of the graph minimum is one, independent of field and graph.
-/
namespace RankLinear
open RankGap.Graph922 RankGap.Profiles Selector
noncomputable section
variable {α K : Type*} [Field K] [Fintype α] (G : SimpleGraph α)

def cost (α : Type*) [Fintype α] : ℕ := Fintype.card α + 1

abbrev Side (α : Type*) [Fintype α] :=
  α ⊕ (Fin (cost α) × (Index α ⊕ Index α))

abbrev Out (α : Type*) [Fintype α] := Side α ⊕ Side α

def block : Selector (Index α) (Side α) :=
  (graph G).direct (((row α).direct (spare α)).copies (cost α))

def build : Selector (Index α) (Out α) :=
  (block G).direct (block G)

variable {N : ℕ}

theorem build_rank (X : Input α (Fin N) K) :
    ((build G).amp X).rank =
    2 * (((graph G).amp X).rank + cost α * (((row α).amp X).rank + ((spare α).amp X).rank)) := by
  rw [build,direct_rank,← two_mul,block,direct_rank,copies_rank,direct_rank]

theorem upper (M : Matrix (α × Fin N) (α × Fin N) K) (h : FitsGraph G M) :
    ((build G).amp (write M)).rank = 2 * (M.rank + cost α * N) := by
  rw [build_rank,graph_write M h,row_write,spare_write,Matrix.rank_zero,add_zero]

theorem least_cheap (K : Type*) [Field K] {n : ℕ} (hn : 0 < n) :
    least K G n < cost α * n := by
  obtain ⟨r,hr,h⟩ := rank_nonempty K G n
  exact ((minimum K G n).2 hr).trans_lt (h.trans_lt (Nat.mul_lt_mul_of_pos_right
    (Nat.lt_succ_self _) hn))

theorem extract (X : Input α (Fin N) K) (hn : 0 < N) :
    ∃ d, 0 < d ∧ d ≤ N ∧ (cost α * d + least K G d) * X.rank ≤
      ((build G).amp X).rank * d := by
  let r := (refBlock X).rank
  let w := ((row α).amp X).rank + ((spare α).amp X).rank
  let p := ((graph G).amp X).rank
  have hr : r ≤ w := (ref_le _).trans (Nat.le_add_right _ _)
  have hX : X.rank ≤ r+w := by rw [← add_assoc]; exact input_le X
  rw [build_rank]
  by_cases h : r = 0
  · refine ⟨1,Nat.one_pos,hn,?_⟩
    have h0 : X.rank ≤ w := by simpa [h] using hX
    rw [mul_one,mul_one]
    have h1 := least_cheap G K Nat.one_pos
    rw [mul_one] at h1
    exact calc
      _ ≤ (cost α + cost α) * w := Nat.mul_le_mul (Nat.add_le_add_left h1.le _) h0
      _ = 2 * (cost α * w) := by ring
      _ ≤ 2 * (p + cost α * w) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  · have h0 : 0 < r := Nat.pos_of_ne_zero h
    refine ⟨r,h0,(refBlock X).rank_le_card_width.trans_eq (Fintype.card_fin _),?_⟩
    have h1 := (least_cheap G K h0).le
    have h2 : least K G r ≤ p := compress G X
    calc
      _ ≤ (cost α * r + least K G r) * (r+w) := Nat.mul_le_mul_left _ hX
      _ ≤ 2 * (least K G r + cost α * w) * r := by
        nlinarith [Nat.mul_le_mul h1 hr]
      _ ≤ 2 * (p + cost α * w) * r := by gcongr

end
end RankLinear
