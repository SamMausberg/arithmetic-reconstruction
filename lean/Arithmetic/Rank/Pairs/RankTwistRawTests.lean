import Arithmetic.Rank.Pairs.RankTwistRawTransfer

/-! Even malformed input frames can be detected by the rank-comparison certificates. -/
noncomputable section
namespace RankStar.Raw
open RankHom RankHom.Finite RankIneq RankIneq.Triples
variable {K : Type} [Field K]

def only (t : ℕ) (S : Support) : Support :=
  (S.filter (fun p => decide (p.1 = t))).map fun p => (0,p.2)

def diag (n : ℕ) : Support := (List.range n).map fun i => (0,i,i)

def matrix (K : Type) [Field K] (n : ℕ) (S : Support) : Fin 3 → Matrix (Fin n) (Fin n) K :=
  fun t => Matrix.of fun i j => sign K S t i j

theorem matrix_only (n : ℕ) (S : Support) (t : Fin 2) :
    matrix K n (only t.val S) = single (read K n S t) := by
  funext z
  ext i j
  by_cases hz : z=0 <;> simp [hz,matrix,sign,only,single,read,Pairs.read,eq_comm,and_comm]

theorem matrix_diag (n : ℕ) : matrix K n (diag n) = single 1 := by
  funext z
  ext i j
  by_cases hz : z=0 <;> simp [hz,matrix,sign,diag,single,Matrix.one_apply,Fin.val_inj,Fin.val_eq_zero_iff,eq_comm]

theorem matrix_nil (n : ℕ) : matrix K n [] = single 0 := by
  funext z
  ext i j
  simp [matrix,sign,single]

theorem isolated {n : ℕ} {S T : Support} {M N : Matrix (Fin n) (Fin n) K}
    (h : matrix K n S = single M) (g : matrix K n T = single N) :
    coeff K n (S,T) = single (M-N) := by
  have he : coeff K n (S,T) = matrix K n S - matrix K n T := rfl
  rw [he,h,g]
  funext t
  by_cases ht : t=0 <;> simp [single,ht]

theorem rank_test {D : Type} [Fintype D] [DecidableEq D] (M : Matrix D D K) :
    (1 : Matrix D D K).rank ≤ M.rank ↔ IsUnit M := by
  rw [Matrix.rank_one]
  constructor
  · intro h
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fintype_fun_eq_card]
    exact le_antisymm M.rank_le_card_width h
  · intro h
    exact (M.rank_of_isUnit h).symm.le

def nonsingular (n : ℕ) (S T : Support) := task (n,(S,T),(diag n,[]))

theorem criterion {n : ℕ} {S T : Support} {M N : Matrix (Fin n) (Fin n) K}
    (h : matrix K n S = single M) (g : matrix K n T = single N) :
    Holds K (nonsingular n S T) ↔ IsUnit (M-N) := by
  simp only [nonsingular,holds,isolated h g,isolated (matrix_diag _) (matrix_nil _),
    sub_zero,Finite.order,rank_test]

def tests (n : ℕ) (S : Support) :=
  [nonsingular n (only 0 S) [],nonsingular n (only 1 S) [],
    nonsingular n (only 0 S) (diag n),nonsingular n (only 1 S) (diag n),
    nonsingular n (only 1 S) (only 0 S)]

theorem positioned (K : Type) [Field K] (n : ℕ) (S : Support) :
    (∀ p ∈ tests n S, Holds K p) ↔ Position (read K n S) := by
  have hx : matrix K n (only 0 S) = single (read K n S 0) := matrix_only _ _ 0
  have hy : matrix K n (only 1 S) = single (read K n S 1) := matrix_only _ _ 1
  simp [tests,criterion hx (matrix_nil _),criterion hy (matrix_nil _),criterion hx (matrix_diag _),
    criterion hy (matrix_diag _),criterion hy hx,Position]

def checks (s : Code) : List RankIneq.Input :=
  Pairs.comparison (s.1,(s.2.1,[]),(s.2.2,[])) :: (tests s.1 s.2.1 ++ tests s.1 s.2.2)

theorem checklist (K : Type) [Field K] (s : Code) : Good K s ↔ ∀ p ∈ checks s, Holds K p := by
  rw [checks,List.forall_mem_cons,List.forall_mem_append,positioned,positioned,Pairs.equivalent]
  simp only [Good,Valid,frame_iff]
  constructor
  · rintro ⟨⟨hx,hy⟩,h⟩
    exact ⟨(RankStar.order _ hx).mp h,hx,hy⟩
  · rintro ⟨h,hx,hy⟩
    exact ⟨⟨hx,hy⟩,(RankStar.order _ hx).mpr h⟩

end RankStar.Raw
