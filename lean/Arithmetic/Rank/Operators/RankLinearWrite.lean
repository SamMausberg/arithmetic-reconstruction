import Arithmetic.Rank.Operators.RankLinearFit

/-! A genuine size-N fit gives equality with input rank 2N. -/
namespace RankLinear
open RankUniversal.Postfix RankGap.Graph922 Selector
noncomputable section
variable {α K : Type*} [Field K] {N : ℕ} {G : SimpleGraph α}

def write (M : Matrix (α × Fin N) (α × Fin N) K) : Input α (Fin N) K :=
  Matrix.of fun p q => match p.1, q.1 with
    | none, none => if p.2 = q.2 then 1 else 0
    | some none, some none => if p.2 = q.2 then 1 else 0
    | some none, some (some (i,j)) => M (i,p.2) (j,q.2)
    | _, _ => 0

variable (M : Matrix (α × Fin N) (α × Fin N) K)

theorem ref_write : refBlock (write M) = 1 := by
  ext i j
  simp [write,refBlock,atRef,Matrix.one_apply]

theorem graph_write (h : FitsGraph G M) : (graph G).amp (write M) = M := by
  classical
  ext ⟨i,u⟩ ⟨j,v⟩
  by_cases hij : i = j
  · subst j
    rw [h.1]
    simp [graph,amp,write,atRef]
  · by_cases ha : G.Adj i j
    · simp [graph,amp,write,hij,ha,slot,atRow]
    · rw [h.2 i j hij ha]
      simp [graph,amp,hij,ha]

theorem spare_write : (spare α).amp (write M) = 0 := by
  ext ⟨_|(_|p),u⟩ ⟨_|(_|q),v⟩ <;> rfl

variable [Fintype α]

theorem row_write : ((row α).amp (write M)).rank = N := by
  have h := ref_le (write M)
  rw [ref_write,Matrix.rank_one,Fintype.card_fin] at h
  exact le_antisymm ((row_le _).trans_eq (Fintype.card_fin _)) h

theorem rank_write : (write M).rank = N + N := by
  let f : Fin N ⊕ Fin N → Index α × Fin N :=
    Sum.elim (fun u => (atRef,u)) (fun u => (atRow,u))
  have he : (write M).submatrix f f = 1 := by
    ext i j
    cases i <;> cases j <;> simp [Matrix.one_apply,write,f,atRef,atRow]
  have hl := sampled_le (write M) f f
  rw [he,Matrix.rank_one,Fintype.card_sum,Fintype.card_fin] at hl
  have hu := input_le (write M)
  rw [spare_write,Matrix.rank_zero,ref_write,Matrix.rank_one,Fintype.card_fin,
    row_write,add_zero] at hu
  exact le_antisymm hu hl

end
end RankLinear
