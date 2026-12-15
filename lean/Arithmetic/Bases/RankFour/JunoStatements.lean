import Arithmetic.Bases.RankFour.JunoExchange

/-! The interfaces for the rank-five splitting and three-lift arguments. -/

noncomputable section
open Set
namespace Rota.Juno
open Rota.Delta

variable {α : Type*}

def Rainbow3 (N : Fin 3 → Rank α) (S : Fin 3 → Set α) : Prop :=
  ∃ f : Fin 3 → Fin 3 → α, (∀ i, BijOn (f i) univ (S i)) ∧
    ∀ j, (N j) (Set.range (fun i => f i j)) = 3

def BridgeStatement (α : Type*) : Prop :=
  ∀ {N : Fin 3 → Rank α} {R : Rank α} {S : Fin 3 → Set α},
    R univ = 2 → (∀ i, N i univ = 3) → (∀ i, ∃ u, R = (N i).over {u}) →
    (∀ i, (N i).Base (S i)) → ¬ Rainbow3 N S →
    (∀ i, ∀ x ∈ S i, ∀ y ∈ S i, x ≠ y → R {x,y} = 2) ∧
    (∀ i j, ∀ x ∈ S i, ∃ y ∈ S j, R {x,y} < 2) ∧
    (∀ i, ∃ j, j ≠ i ∧ (N j).Base (S i))

def CompleteStatement (α : Type*) [Finite α] : Prop :=
  ∀ {M : Rank α} {D X Y : Set α} {u v w a b : α},
    M.Base X → M.Base Y → M univ = 5 → M D = 2 → M.over D {u,v,w} = 3 →
    M.over D {a,b,u} = 3 →
    Fill (M.over D) (M.res {u,w} X) (M.res {u,v} Y) a b ∨
    Fill (M.over D) (M.res {u,v} X) (M.res {u,w} Y) a b

end Rota.Juno
