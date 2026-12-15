import Arithmetic.Rank.Decidability.RankGraphCode
import Arithmetic.Rank.Decidability.RankSigmaFlatten
import Mathlib.Data.List.FinRange

/-!
Arbitrary finite simple graphs can be represented by the sparse codes.
The fitting matrix has fixed diagonal blocks, zeros on all prohibited
pairs, and one independent variable per allowed ordered pair. The cost
set agrees exactly with the polynomial problem at every block size.
-/
namespace RankUniversal.Graphs
open RankGap.Graph922 NCPoly Postfix
noncomputable section
open scoped Classical

theorem represents {α : Type} [Fintype α] (G : SimpleGraph α) :
    ∃ s : GraphInput, ∀ (K : Type*) [Field K] (n : ℕ),
      rankSet K G n = rankSet K (graph s) n := by
  let e := Fintype.equivFin α
  let B := (Finset.univ.filter (fun p : α × α => ¬G.Adj p.1 p.2)).toList.map
    (fun p => ((e p.1).val,(e p.2).val))
  have hb (i j : α) : ((e i).val,(e j).val) ∈ B ↔ ¬ G.Adj i j := by
    simp [B,List.mem_map,Fin.val_inj,e.injective.eq_iff]
  let s : GraphInput := (Fintype.card α,B)
  have he (i j : α) : G.Adj i j ↔ (graph s).Adj (e i) (e j) := by
    rw [adjacent]
    change G.Adj i j ↔ e i ≠ e j ∧ ((e i).val,(e j).val) ∉ B ∧ ((e j).val,(e i).val) ∉ B
    rw [hb,hb,not_not,not_not]
    exact ⟨fun h => ⟨e.injective.ne h.ne,h,h.symm⟩,fun h => h.2.1⟩
  exact ⟨s,fun K _ n => RankGap.Ternary.Export.congr_rank K e he n⟩

variable (s : GraphInput) (K : Type*) [Field K]

def polynomial : Matrix (Fin s.1) (Fin s.1) (Expr (Fin s.1 × Fin s.1)) :=
  Matrix.of fun i j =>
    if i = j then 1 else if (graph s).Adj i j then .var (i,j) else 0

theorem fits {n : ℕ} (X : (Fin s.1 × Fin s.1) → Matrix (Fin n) (Fin n) K) :
    FitsGraph (graph s) (expand (polynomial s) X) := by
  constructor
  · intro i a b
    simp [polynomial,Matrix.one_apply]
  · intro i j h h' a b
    simp [polynomial,h,h']

theorem recovered {n : ℕ} {M : Matrix (Fin s.1 × Fin n) (Fin s.1 × Fin n) K}
    (h : FitsGraph (graph s) M) :
    ∃ X : (Fin s.1 × Fin s.1) → Matrix (Fin n) (Fin n) K,
      expand (polynomial s) X = M := by
  refine ⟨fun p => Matrix.of (fun i j => M (p.1,i) (p.2,j)),?_⟩
  apply Matrix.ext
  rintro ⟨i,a⟩ ⟨j,b⟩
  by_cases he : i = j
  · subst j
    simp [polynomial,Matrix.one_apply,h.1]
  · by_cases ha : (graph s).Adj i j
    · simp [polynomial,he,ha]
    · simp [polynomial,he,ha,h.2 i j he ha]

theorem costs_graph : NCPoly.costs K (polynomial s) = ratios K (graph s) := by
  ext x
  constructor
  · rintro ⟨n,hn,X,rfl⟩
    exact ⟨n,hn,_,⟨_,fits s K X,rfl⟩,rfl⟩
  · rintro ⟨n,hn,_,⟨M,hM,rfl⟩,rfl⟩
    obtain ⟨X,rfl⟩ := recovered s K hM
    exact ⟨n,hn,X,rfl⟩

def cellName (p : Fin s.1 × Fin s.1) := Nat.pair p.1.val p.2.val

def cap := Nat.pair s.1 s.1

theorem variable_injective :
    Function.Injective (fun p => index (cap s) (cellName s p)) := by
  have h (p : Fin s.1 × Fin s.1) : cellName s p ≤ cap s :=
    ((Nat.pair_lt_pair_left _ p.1.isLt).trans (Nat.pair_lt_pair_right _ p.2.isLt)).le
  intro p q he
  have hi := congrArg Fin.val he
  simp only [index,min_eq_left (h _)] at hi
  exact Prod.ext (Fin.ext (Nat.pair_eq_pair.mp hi).1) (Fin.ext (Nat.pair_eq_pair.mp hi).2)

def instruction (i j : ℕ) : Word :=
  if i = j then [(1,1)] else if (i,j) ∈ s.2 ∨ (j,i) ∈ s.2 then [(1,0)]
    else [(0,Nat.pair i j)]

def instanceCode : Instance :=
  (cap s,s.1,s.1,(List.range s.1).map (fun i => (List.range s.1).map (instruction s i)))

theorem instruction_eq (i j : Fin s.1) :
    instruction s i j = serialize (cellName s) (polynomial s i j) := by
  by_cases h : i = j
  · subst j
    simp [polynomial,instruction]
    rfl
  · by_cases hb : (i.val,j.val) ∈ s.2 ∨ (j.val,i.val) ∈ s.2
    · have hn : ¬(graph s).Adj i j := by rw [adjacent]; tauto
      simp [instruction,Fin.val_inj,h,hb,polynomial,hn]
      rfl
    · have ha : (graph s).Adj i j := by rw [adjacent]; tauto
      simp [instruction,Fin.val_inj,h,hb,polynomial,ha]
      rfl

theorem instance_eq :
    instanceCode s = Postfix.data (cap s) (cellName s) (polynomial s)
      (List.finRange s.1) (List.finRange s.1) := by
  have hm {α : Type} (f : ℕ → α) :
      (List.range s.1).map f = (List.finRange s.1).map (fun i => f i.val) := by
    rw [←List.map_coe_finRange,List.map_map]
    rfl
  simp only [instanceCode,Postfix.data,grid,List.length_finRange,hm,instruction_eq]

theorem instance_costs : NCPoly.costs K (matrix (instanceCode s)) = ratios K (graph s) := by
  have h : Covers (List.finRange s.1) := by intro i; simp
  rw [instance_eq,data_costs _ _ _ h h (variable_injective s),costs_graph]

end
end RankUniversal.Graphs
