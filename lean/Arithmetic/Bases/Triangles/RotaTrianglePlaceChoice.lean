import Arithmetic.Bases.Triangles.RotaTrianglePlaceLines

/-! Greedy choice. All restrictions are tested before enabling the new reservations. -/
noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical
variable {G α τ : Type*}
namespace Positive.Place
variable [Group G]
variable {H : Positive α τ} {a : α} {S : Set α} {f : α → G}
    {R : τ → Set (Tri G)} {κ : τ → Fin 3} {P₀ : Set (Tri G)} {K : ℕ} {z : G}

local notation "ι₀" => H.color a
local notation "r₀" => (fun (t : τ) => f (H.edge t (H.color a+1)))
local notation "c₀" => (fun (t : τ) => f (H.edge t (H.color a+2)))

structure Fresh (H : Positive α τ) (S : Set α) (f : α → G) (R : τ → Set (Tri G))
    (P₀ : Set (Tri G)) (K : ℕ) (a : α) (z : G) : Prop where
  light : z ∉ heavy H S f R K (H.color a)
  new : ∀ t ∈ H.incident a, ∀ b, ∀ u ∈ H.incident (H.edge t b),
    z ≠ f (H.edge u (H.color a))
  cross : ∀ t ∈ H.incident a, ∀ u ∈ H.incident a,
    z ≠ third (f (H.edge t (H.color a+1))) (f (H.edge u (H.color a+2)))
  clear : ∀ t ∈ H.incident a, ∀ b, Clear H S f R P₀ K (H.color a)
    (f (H.edge t (H.color a+1))) (f (H.edge t (H.color a+2))) b z

variable [Fintype G] [Fintype τ]

lemma Good.choose (h : Good H S f R κ P₀ K) (hs : H.Small K) (lo : 100 ≤ K)
    (hi : 1200*K ≤ Fintype.card G) (old : ∀ i x, {p ∈ P₀ | p i = x}.ncard ≤ K)
    (ha : a ∉ H.anchor) : ∃ z, Fresh H S f R P₀ K a z := by
  have deg (v : α) : (H.incident v).ncard ≤ K := by
    by_cases hv : v ∈ H.anchor
    · exact hs.high v hv
    exact (hs.low v hv).trans (by omega)
  have la := hs.low a ha
  have hot : Cost (fun z => z ∉ heavy H S f R K ι₀) K :=
    cost_avoid id Function.injective_id (h.heavy_bound hs lo _)
  have neigh : Cost (fun z => ∀ t ∈ H.incident a, ∀ b, ∀ u ∈ H.incident (H.edge t b),
      z ≠ f (H.edge u ι₀)) (4*(3*(K*1))) :=
    cost_all (P := fun t z => ∀ b, ∀ u ∈ H.incident (H.edge t b), z ≠ f (H.edge u ι₀)) la
      fun t _ => cost_three (P := fun b z => ∀ u ∈ H.incident (H.edge t b),
        z ≠ f (H.edge u ι₀)) fun b => cost_all
          (P := fun u z => z ≠ f (H.edge u ι₀)) (deg _) fun u _ => cost_ne _
  have cross : Cost (fun z => ∀ t ∈ H.incident a, ∀ u ∈ H.incident a,
      z ≠ third (r₀ t) (c₀ u)) (4*(4*1)) :=
    cost_all (P := fun t z => ∀ u ∈ H.incident a, z ≠ third (r₀ t) (c₀ u)) la
      fun t _ => cost_all (P := fun u z => z ≠ third (r₀ t) (c₀ u)) la
        fun u _ => cost_ne _
  have free : Cost (fun z => ∀ t ∈ H.incident a, ∀ b,
      Clear H S f R P₀ K ι₀ (r₀ t) (c₀ t) b z) (4*(3*(12*K+3*K))) :=
    cost_all (P := fun t z => ∀ b, Clear H S f R P₀ K ι₀ (r₀ t) (c₀ t) b z) la
      fun t _ => cost_three (P := Clear H S f R P₀ K ι₀ (r₀ t) (c₀ t))
        (h.line_cost hs lo old ι₀ (r₀ t) (c₀ t))
  obtain ⟨z,h₁,h₂,h₃,h₄⟩ :=
    (hot.both (neigh.both (cross.both free))).exists_good (by omega)
  exact ⟨z,h₁,h₂,h₃,h₄⟩

end Positive.Place
end Rota.Triangle
