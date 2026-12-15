import Arithmetic.Rank.Decidability.RankStrictObstruction

/-!
A graph fitting-rank upper bound cN is equivalent to a system of
quadratic matrix equations at exactly the same block size N. The
minimum residual rank equals the exact excess over cN.
-/
namespace RankUniversal.Graphs.Strict
open NCPoly RankGap.Graph922 RankGap.Ternary.Compile
noncomputable section

variable {α β γ K : Type*} [Field K]

theorem factored [Fintype α] [Fintype β] [Fintype γ] (M : Matrix α β K) :
    M.rank ≤ Fintype.card γ ↔ ∃ A : Matrix α γ K, ∃ B : Matrix γ β K, M = A*B := by
  classical
  constructor
  · intro h
    obtain ⟨A,B,he⟩ := rank_factors M
    obtain ⟨e⟩ : Nonempty (Fin M.rank ↪ γ) :=
      Function.Embedding.nonempty_of_card_le (by simpa using h)
    let R : Matrix (Fin M.rank) γ K := Matrix.of fun i j => if e i = j then 1 else 0
    let S : Matrix γ (Fin M.rank) K := Matrix.of fun j i => if e i = j then 1 else 0
    have hrs : R*S = 1 := by
      ext i j
      simp [R,S,Matrix.mul_apply,Matrix.one_apply,e.injective.eq_iff,eq_comm]
    refine ⟨A*R,S*B,?_⟩
    rw [Matrix.mul_assoc,←Matrix.mul_assoc R,hrs,Matrix.one_mul]
    exact he
  · rintro ⟨A,B,rfl⟩
    exact (Matrix.rank_mul_le_left A B).trans A.rank_le_card_width

theorem rank_split [Fintype α] [Fintype β] (M : Matrix α β K) (q : ℕ) :
    ∃ V : Matrix α β K, V.rank ≤ q ∧ (M-V).rank ≤ M.rank-q := by
  let γ := Fin q ⊕ Fin (M.rank-q)
  have hd : M.rank ≤ Fintype.card γ := by
    simp only [γ,Fintype.card_sum,Fintype.card_fin]
    omega
  obtain ⟨A,B,h⟩ := (factored M).mp hd
  let A₁ := A.submatrix id Sum.inl
  let B₁ := B.submatrix Sum.inl id
  let A₂ := A.submatrix id Sum.inr
  let B₂ := B.submatrix Sum.inr id
  have ht : M = A₁*B₁ + A₂*B₂ := by
    apply Matrix.ext
    intro i j
    have he := congrArg (fun T => T i j) h
    simpa only [γ,A₁,B₁,A₂,B₂,Matrix.add_apply,Matrix.mul_apply,Fintype.sum_sum_type,
      Matrix.submatrix_apply,id] using he
  refine ⟨A₁*B₁,rank_of_factor rfl,?_⟩
  have hr : M-A₁*B₁ = A₂*B₂ := by rw [sub_eq_iff_eq_add,add_comm]; exact ht
  rw [hr]
  exact rank_of_factor rfl

theorem rank_diff [Fintype α] [Fintype β] (M V : Matrix α β K) :
    M.rank ≤ (M-V).rank + V.rank := by
  calc
    M.rank = ((M-V)+V).rank := by rw [sub_add_cancel]
    _ ≤ _ := by
      unfold Matrix.rank
      rw [Matrix.mulVecLin_add]
      exact RankGap.Transfer.rk_add _ _

variable (s : GraphInput) (c : ℕ)

abbrev Var := ((Fin s.1 × Fin c) ⊕ (Fin c × Fin s.1)) ⊕ (Fin s.1 × Fin s.1)

def sumExpr {ι : Type*} (l : List (Expr ι)) : Expr ι :=
  l.foldr (fun a b => a+b) 0

def term (i j : Fin s.1) (k : Fin c) : Expr (Var s c) :=
  .mul (.var (.inl (.inl (i,k)))) (.var (.inl (.inr (k,j))))

def dot (i j : Fin s.1) : Expr (Var s c) :=
  sumExpr ((List.finRange c).map (term s c i j))

def formula : Matrix (Fin s.1) (Fin s.1) (Expr (Var s c)) :=
  Matrix.of fun i j =>
    (if i = j then 1 else if edge s i j then Expr.var (.inr (i,j)) else 0) - dot s c i j

variable {n : ℕ} (X : Var s c → Matrix (Fin n) (Fin n) K)

def left : Matrix (Fin s.1 × Fin n) (Fin c × Fin n) K :=
  Matrix.of fun i j => X (.inl (.inl (i.1,j.1))) i.2 j.2

def right : Matrix (Fin c × Fin n) (Fin s.1 × Fin n) K :=
  Matrix.of fun i j => X (.inl (.inr (i.1,j.1))) i.2 j.2

theorem sum_eval {ι R : Type*} [Ring R] (Y : ι → R) (l : List (Expr ι)) :
    eval Y (sumExpr l) = (l.map (eval Y)).sum := by
  induction l with
  | nil => exact eval_zero _
  | cons x xs ih =>
    change eval Y x + eval Y (sumExpr xs) = _
    rw [ih,List.map_cons,List.sum_cons]

theorem dot_eval (i j : Fin s.1) (u v : Fin n) :
    eval X (dot s c i j) u v = (left s c X * right s c X) (i,u) (j,v) := by
  rw [dot,sum_eval,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  simp [term,eval,Matrix.sum_apply,Matrix.mul_apply,left,right,Fintype.sum_prod_type]

theorem expanded :
    NCPoly.expand (formula s c) X =
      NCPoly.expand (polynomial s) (fun p => X (.inr p)) - left s c X * right s c X := by
  apply Matrix.ext
  rintro ⟨i,u⟩ ⟨j,v⟩
  rw [Matrix.sub_apply,expand_apply,formula,Matrix.of_apply,eval_sub,Matrix.sub_apply,dot_eval,
    expand_apply,polynomial,Matrix.of_apply]
  have he := edge_iff s i j
  split_ifs <;> first | rfl | tauto

theorem rank_profile {r : ℕ} (hr : IsLeast (rankSet K (graph s) n) r) :
    IsLeast {m | ∃ X : Var s c → Matrix (Fin n) (Fin n) K, m = NCPoly.rank (formula s c) X}
      (r-c*n) := by
  have low (Y : Var s c → Matrix (Fin n) (Fin n) K) :
      r-c*n ≤ NCPoly.rank (formula s c) Y := by
    let M := NCPoly.expand (polynomial s) (fun p => Y (.inr p))
    let V := left s c Y * right s c Y
    have hm : r ≤ M.rank := hr.2 ⟨M,fits s K _,rfl⟩
    have hv : V.rank ≤ c*n := by
      have hh := (factored (γ := Fin c × Fin n) V).mpr ⟨left s c Y,right s c Y,rfl⟩
      simpa using hh
    have ht := rank_diff M V
    rw [NCPoly.rank,expanded]
    change _ ≤ (M-V).rank
    omega
  constructor
  · obtain ⟨M,hM,hm⟩ := hr.1
    obtain ⟨Y,hY⟩ := recovered s K hM
    obtain ⟨V,hv,hd⟩ := rank_split M (c*n)
    obtain ⟨A,B,h⟩ := (factored (γ := Fin c × Fin n) V).mp (by simpa using hv)
    let Z : Var s c → Matrix (Fin n) (Fin n) K :=
      Sum.elim (Sum.elim (fun p => Matrix.of fun i j => A (p.1,i) (p.2,j))
        (fun p => Matrix.of fun i j => B (p.1,i) (p.2,j))) Y
    refine ⟨Z,le_antisymm (low Z) ?_⟩
    rw [NCPoly.rank,expanded,show left s c Z = A from rfl,show right s c Z = B from rfl,←h]
    change (NCPoly.expand (polynomial s) Y - V).rank ≤ r-c*n
    rw [hY,←hm]
    exact hd
  · rintro _ ⟨Y,rfl⟩
    exact low Y

theorem solvable (K : Type*) [Field K] (n : ℕ) :
    HasSolution (formula s c) K n ↔ ∃ r ∈ rankSet K (graph s) n, r ≤ c*n := by
  obtain ⟨r,hr⟩ := rank_minimum K s n
  have h := rank_profile s c hr
  constructor
  · rintro ⟨X,hX⟩
    have hl := h.2 ⟨X,((rank_zero_iff _ X).mpr hX).symm⟩
    exact ⟨r,hr.1,by omega⟩
  · rintro ⟨t,ht,hle⟩
    obtain ⟨X,hX⟩ := h.1
    exact ⟨X,(rank_zero_iff _ X).mp (hX.symm.trans (Nat.sub_eq_zero_of_le ((hr.2 ht).trans hle)))⟩

end
end RankUniversal.Graphs.Strict
