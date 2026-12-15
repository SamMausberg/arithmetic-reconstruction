import Arithmetic.Rank.Fields.RankIneqNormal
namespace RankIneq
open RankUniversal RankUniversal.Postfix NCPoly RankUniversal.Graphs.Strict

def norm (c : ℕ) (s : Frame) (i j : ℕ) : Word :=
  (wordOps c).run (word (c,s) i j)

def term (c : ℕ) (s : Frame) (i j k : ℕ) : Word :=
  norm c s i k ++ [(0,c+1+Nat.pair k j),(4,0)]

def diff (c : ℕ) (s : Frame) (i j : ℕ) : Word :=
  (if i=j then [(1,1)] else [(1,0)]) ++
    sumWords ((List.range s.2.1).map (term c s i j)) ++ [(2,0),(3,0)]

def system (s : Input) : Instance :=
  let a := s.2.1
  let b := s.2.2
  (topIndex s.1 b.1 b.2.1,a.1+b.1,a.2.1+b.1,
    ((List.range a.1).map fun i => (List.range a.2.1).map (norm s.1 a i) ++
      List.replicate b.1 [(1,0)]) ++
    ((List.range b.1).map fun i => List.replicate a.2.1 [(1,0)] ++
      (List.range b.1).map (diff s.1 b i)))

def both (a b : ℕ) : List (Fin a ⊕ Fin b) :=
  ((List.finRange a).map Sum.inl) ++ ((List.finRange b).map Sum.inr)

theorem covers (a b : ℕ) : Covers (both a b) := by rintro (i|i) <;> simp [both]

theorem serialized_zero {ι : Type} (u : ι → ℕ) : serialize u 0 = [(1,0)] := rfl
theorem serialized_one {ι : Type} (u : ι → ℕ) : serialize u 1 = [(1,1)] := rfl
theorem serialized_mul {ι : Type} (u : ι → ℕ) (p q : Expr ι) :
    serialize u (p*q) = serialize u p ++ serialize u q ++ [(4,0)] := rfl

theorem printed_diff (c : ℕ) (s : Frame) (i j : Fin s.1) :
    serialize name (residual (matrix (c,s)) i j) = diff c s i j := by
  rw [residual,Matrix.of_apply,diff]
  change serialize name (if i=j then (1 : Expr (Var (Fin (c+1)) s.2.1 s.1)) else 0) ++
      (serialize name (sumExpr _) ++ [(2,0)]) ++ [(3,0)] = _
  rw [printed_sum,←List.map_coe_finRange,List.map_map,List.map_map]
  simp only [Function.comp_def,serialize,matrix,Matrix.of_apply,printed,
    List.append_assoc,Fin.val_inj]
  by_cases h : i=j <;> simp [h,term,norm,name,serialized_zero,serialized_one]

theorem range_map {n : ℕ} {α : Type} (f : ℕ → α) :
    (List.range n).map f = (List.finRange n).map (fun i => f i.val) := by
  rw [←List.map_coe_finRange,List.map_map]; rfl

theorem printed_system (s : Input) :
    system s = Postfix.data (topIndex s.1 s.2.2.1 s.2.2.2.1) name
      (formula (matrix (s.1,s.2.1)) (matrix (s.1,s.2.2)))
      (both s.2.1.1 s.2.2.1) (both s.2.1.2.1 s.2.2.1) := by
  simp only [system,data,grid,both,List.length_append,List.length_map,List.length_finRange,
    List.map_append,List.map_map,Function.comp_def,formula,diagSum,
    Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂,Matrix.map_apply,Matrix.of_apply,range_map]
  simp [matrix,norm,printed,serialized_zero]
  exact fun i j => (printed_diff s.1 s.2.2 i j).symm

noncomputable section
theorem holds_iff (K : Type*) [Field K] (s : Input) :
    Holds K s ↔ (s.2.2.1:ℝ) ∈ lowerBounds (NCPoly.costs K (matrix (system s))) := by
  rw [printed_system,data_costs _ _ _ (covers _ _) (covers _ _) (names _ _ _)]
  exact bound _ _ K

end
end RankIneq
