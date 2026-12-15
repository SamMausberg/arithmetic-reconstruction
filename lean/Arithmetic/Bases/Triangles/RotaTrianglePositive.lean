import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Assigning a sparse linear family of triples
Each formal vertex has one of three parts. Anchors have prescribed images
in the group, while every unassigned vertex has degree at most four.
-/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical

abbrev Tri (G : Type*) := Fin 3 → G

variable {G α τ : Type*}

def triple (i : Fin 3) (x y z : G) : Tri G :=
  fun k => if k = i then x else if k = i+1 then y else z

structure Positive (α τ : Type*) where
  color : α → Fin 3
  edge : τ → Fin 3 → α
  anchor : Set α
  proper : ∀ t i, color (edge t i) = i
  linear : ∀ t u i j, i ≠ j → edge t i = edge u i → edge t j = edge u j → t = u
  single : ∀ t i j, edge t i ∈ anchor → edge t j ∈ anchor → i = j

namespace Positive

def incident (H : Positive α τ) (a : α) : Set τ :=
  {t | H.edge t (H.color a) = a}

def targets (H : Positive α τ) (f : α → G) (t : τ) : Tri G := fun i => f (H.edge t i)

structure Small (H : Positive α τ) (K : ℕ) : Prop where
  low : ∀ a ∉ H.anchor, (H.incident a).ncard ≤ 4
  high : ∀ a ∈ H.anchor, (H.incident a).ncard ≤ K
  total : 10 * Nat.card τ ≤ K^2

def Fixed (H : Positive α τ) (f₀ : α → G) : Prop :=
  Set.InjOn (fun a => (H.color a,f₀ a)) H.anchor

end Positive

variable [Group G]

def third (x y : G) := (x*y)⁻¹

def ref (i : Fin 3) (x y : G) : Tri G := triple i x y (third x y)

def Latin (p : Tri G) : Prop := p 0 * p 1 * p 2 = 1

def roots (i : Fin 3) (x y z : G) : Set (Tri G) :=
  {ref i x y,ref (i+1) y z,ref (i+2) z x,ref (i+1) (third z x) (third x y)}

def rootSet (T : τ → Tri G) (κ : τ → Fin 3) (t : τ) : Set (Tri G) :=
  roots (κ t) (T t (κ t)) (T t (κ t+1)) (T t (κ t+2))

structure Ready (K : ℕ) (P₀ : Set (Tri G)) (T : τ → Tri G) (κ : τ → Fin 3) : Prop where
  off : ∀ t, T t (κ t+2) ≠ third (T t (κ t)) (T t (κ t+1))
  avoid : ∀ t, Disjoint (rootSet T κ t) P₀
  disjoint : Pairwise fun t u => Disjoint (rootSet T κ t) (rootSet T κ u)
  bound : ∀ i x, {p ∈ P₀ ∪ ⋃ t, rootSet T κ t | p i = x}.ncard ≤ 12*K

def Installation (G : Type*) [Group G] [Fintype G] : Prop :=
  ∀ {α τ : Type} [Fintype α] [Fintype τ] (H : Positive α τ) (f₀ : α → G)
    (P₀ : Set (Tri G)) (K : ℕ), H.Fixed f₀ → H.Small K → 100 ≤ K →
    1200*K ≤ Fintype.card G → (∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K) →
    ∃ f : α → G, Set.EqOn f f₀ H.anchor ∧ ∃ κ : τ → Fin 3, Ready K P₀ (H.targets f) κ

end Rota.Triangle
