import Arithmetic.Rank.Decidability.RankStrictFactors

/-!
Print the factor equations in the total postfix language. At every
block size the code has a solution exactly when the original rectangular
factor equations do. All dimensions are variable input.
-/
namespace RankUniversal.Graphs.Strict
open NCPoly Postfix Primrec RankGap.Ternary.Compile RankGap.Graph922
noncomputable section

variable (s : GraphInput) (c : ℕ)

def label : Var s c → ℕ
  | .inl (.inl (i,k)) => Nat.pair 0 (Nat.pair i k)
  | .inl (.inr (k,j)) => Nat.pair 1 (Nat.pair j k)
  | .inr (i,j) => Nat.pair 2 (Nat.pair i j)

def ceiling := Nat.pair 3 (Nat.pair s.1 (c+s.1))

theorem labels : Function.Injective (fun i => index (ceiling s c) (label s c i)) := by
  have hp (u : ℕ) (hu : u < 3) (i : Fin s.1) (k : ℕ) (hk : k < c+s.1) :
      Nat.pair u (Nat.pair i k) ≤ ceiling s c :=
    ((Nat.pair_lt_pair_left _ hu).trans ((Nat.pair_lt_pair_right _
      (Nat.pair_lt_pair_left _ i.isLt)).trans
        (Nat.pair_lt_pair_right _ (Nat.pair_lt_pair_right _ hk)))).le
  have hm (x : Var s c) : label s c x ≤ ceiling s c := by
    rcases x with (⟨i,k⟩|⟨k,j⟩)|⟨i,j⟩ <;> apply hp <;> omega
  intro x y h
  have he := congrArg Fin.val h
  simp only [index,min_eq_left (hm _)] at he
  rcases x with (⟨i,k⟩|⟨k,j⟩)|⟨i,j⟩ <;> rcases y with (⟨i',k'⟩|⟨k',j'⟩)|⟨i',j'⟩ <;>
    simp [label,Nat.pair_eq_pair,Fin.val_inj] at he ⊢ <;> tauto

def sumWords (l : List Word) : Word :=
  l.foldr (fun w t => w ++ t ++ [(3,0)]) [(1,0)]

def productWord (i j k : ℕ) : Word :=
  [(0,Nat.pair 0 (Nat.pair i k)),(0,Nat.pair 1 (Nat.pair j k)),(4,0)]

def dotWord (i j : ℕ) : Word :=
  sumWords ((List.range c).map (productWord i j))

def entryWord (i j : ℕ) : Word :=
  (if i = j then [(1,1)] else if edge s i j then [(0,Nat.pair 2 (Nat.pair i j))]
    else [(1,0)]) ++ dotWord c i j ++ [(2,0),(3,0)]

theorem printed_sum {ι : Type*} (u : ι → ℕ) (p : List (Expr ι)) :
    serialize u (sumExpr p) = sumWords (p.map (serialize u)) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    change serialize u x ++ serialize u (sumExpr p) ++ [(3,0)] =
      serialize u x ++ sumWords (p.map (serialize u)) ++ [(3,0)]
    rw [ih]

theorem printed_dot (i j : Fin s.1) :
    serialize (label s c) (dot s c i j) = dotWord c i j := by
  rw [dot,printed_sum,dotWord,←List.map_coe_finRange,List.map_map,List.map_map]
  rfl

theorem printed_entry (i j : Fin s.1) :
    serialize (label s c) (formula s c i j) = entryWord s c i j := by
  rw [formula,Matrix.of_apply,entryWord]
  change serialize (label s c) _ ++ (serialize (label s c) (dot s c i j) ++ [(2,0)]) ++
    [(3,0)] = _
  rw [printed_dot]
  simp only [List.append_assoc]
  have h : i.val = j.val ↔ i = j := Fin.val_inj
  split_ifs <;> first | rfl | tauto

def system : Instance :=
  (ceiling s c,s.1,s.1,(List.range s.1).map fun i => (List.range s.1).map (entryWord s c i))

theorem printed_system :
    system s c = Postfix.data (ceiling s c) (label s c) (formula s c)
      (List.finRange s.1) (List.finRange s.1) := by
  have hm {α : Type} (f : ℕ → α) :
      (List.range s.1).map f = (List.finRange s.1).map (fun i => f i.val) := by
    rw [← List.map_coe_finRange,List.map_map]
    rfl
  simp only [system,Postfix.data,grid,List.length_finRange,hm,printed_entry]

theorem system_profile {K : Type*} [Field K] {n r : ℕ}
    (hr : IsLeast (rankSet K (graph s) n) r) :
    IsLeast {m | ∃ X : Fin ((system s c).1+1) → Matrix (Fin n) (Fin n) K,
      m = NCPoly.rank (matrix (system s c)) X} (r-c*n) := by
  rw [printed_system]
  have hv : Covers (List.finRange s.1) := by intro i; simp
  have h := rank_profile s c hr
  constructor
  · obtain ⟨X,hX⟩ := h.1
    let Y := Function.extend (fun i => index (ceiling s c) (label s c i)) X 0
    have he : (fun i => Y (index (ceiling s c) (label s c i))) = X :=
      funext fun i => (labels s c).extend_apply X 0 i
    exact ⟨Y,by rw [data_rank _ _ _ hv hv,he,hX]⟩
  · rintro _ ⟨X,rfl⟩
    rw [data_rank _ _ _ hv hv]
    exact h.2 ⟨_,rfl⟩

theorem system_solution (K : Type*) [Field K] (n : ℕ) :
    HasSolution (matrix (system s c)) K n ↔ ∃ r ∈ rankSet K (graph s) n, r ≤ c*n := by
  rw [printed_system,←solvable]
  have hv : Covers (List.finRange s.1) := by intro i; simp
  constructor
  · rintro ⟨X,h⟩
    have hx := (rank_zero_iff _ X).mpr h
    rw [data_rank _ _ _ hv hv] at hx
    exact ⟨_,(rank_zero_iff _ _).mp hx⟩
  · rintro ⟨X,h⟩
    let Y := Function.extend (fun i => index (ceiling s c) (label s c i)) X 0
    have he : (fun i => Y (index (ceiling s c) (label s c i))) = X :=
      funext fun i => (labels s c).extend_apply X 0 i
    refine ⟨Y,(rank_zero_iff _ Y).mp ?_⟩
    rw [data_rank _ _ _ hv hv,he]
    exact (rank_zero_iff _ _).mpr h

end
end RankUniversal.Graphs.Strict
