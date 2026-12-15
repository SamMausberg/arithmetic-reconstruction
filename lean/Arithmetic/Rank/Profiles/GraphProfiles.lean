import Mathlib.Combinatorics.SimpleGraph.ConcreteColorings
import Arithmetic.Rank.Bounds.RankCorrection
import Arithmetic.Rank.Circuits.TransferPacking
import Arithmetic.Rank.Profiles.FiniteProfile

/-!
# Exact graph profiles are subadditive

The direct product of two factorizations suffices. In particular a
minimum-rank argument needs no specified ordering of the block indices.
-/
namespace RankGap.Profiles
open Module Graph922 Transfer
noncomputable section

variable {α K : Type*} [Field K]
  {G : SimpleGraph α} {V W U T : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U] [AddCommGroup T] [Module K T]

def doubled (x : Vertex K V W) (y : Vertex K U T) :
    Vertex K (V × U) (W × T) where
  Q := x.Q.prodMap y.Q
  L := x.L.prodMap y.L
  diag := by
    rintro ⟨v,u⟩
    exact Prod.ext (x.diag v) (y.diag u)

theorem matches_double {v : α → Vertex K V W} {u : α → Vertex K U T}
    (hv : Matches G v) (hu : Matches G u) :
    Matches G (fun i => doubled (v i) (u i)) := by
  rintro i j he hn ⟨x,y⟩
  exact Prod.ext (hv i j he hn x) (hu i j he hn y)

variable [Fintype α]

theorem rank_add_le {a b n m : ℕ} (ha : a ∈ rankSet K G n) (hb : b ∈ rankSet K G m) :
    ∃ t ∈ rankSet K G (n+m), t ≤ a+b := by
  obtain ⟨A,hA,rfl⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  have h := matches_double (factor_matches A hA) (factor_matches B hB)
  obtain ⟨D,fit,hd⟩ := upper_from_factors (N := n+m) _ h (by simp [finrank_prod])
  rw [finrank_prod, factor_size, factor_size] at hd
  exact ⟨D.rank,⟨D,fit,rfl⟩,hd⟩

theorem colour_upper (K : Type*) [Field K] {q : ℕ} (h : Gᶜ.Colorable q) (N : ℕ) :
    ∃ r ∈ rankSet K G N, r ≤ q*N := by
  classical
  obtain ⟨c⟩ := h
  let v (i : α) := coordinate K (Fin N → K) (c i)
  have hv : Matches G v := by
    intro i j he hn x
    have hc : c i ≠ c j := c.map_rel' (show Gᶜ.Adj i j from ⟨he,hn⟩)
    change (Pi.single (c j) x : Fin q → Fin N → K) (c i) = 0
    rw [Pi.single_eq_of_ne hc]
  obtain ⟨M,hM,hr⟩ := upper_from_factors (N := N) _ hv (by simp)
  exact ⟨M.rank,⟨M,hM,rfl⟩,by simpa [finrank_pi_fintype] using hr⟩

theorem rank_nonempty (K : Type*) [Field K] (G : SimpleGraph α) (N : ℕ) :
    ∃ r ∈ rankSet K G N, r ≤ Fintype.card α * N :=
  colour_upper K ⟨⟨Fintype.equivFin α, fun {_ _} h =>
    (Fintype.equivFin α).injective.ne h.ne⟩⟩ N

def least (K : Type*) [Field K] (G : SimpleGraph α) (N : ℕ) :=
  sInf (rankSet K G N)

theorem minimum (K : Type*) [Field K] (G : SimpleGraph α) (N : ℕ) :
    IsLeast (rankSet K G N) (least K G N) := by
  obtain ⟨r,hr,_⟩ := rank_nonempty K G N
  exact ⟨Nat.sInf_mem ⟨r,hr⟩, fun _ h => Nat.sInf_le h⟩

theorem subadd (K : Type*) [Field K] (G : SimpleGraph α) :
    Profile.Subadd (least K G) := by
  constructor
  · obtain ⟨r,hr,hle⟩ := rank_nonempty K G 0
    exact Nat.eq_zero_of_le_zero ((minimum K G 0).2 hr |>.trans (by simpa using hle))
  · intro n m
    obtain ⟨_,ht,hle⟩ := rank_add_le (minimum K G n).1 (minimum K G m).1
    exact ((minimum K G (n+m)).2 ht).trans hle

theorem ratios_nonempty (K : Type*) [Field K] (G : SimpleGraph α) :
    (ratios K G).Nonempty :=
  ⟨_,1,Nat.one_pos,_,(minimum K G 1).1,rfl⟩

theorem lower_zero (K : Type*) [Field K] (G : SimpleGraph α) :
    (0:ℝ) ∈ lowerBounds (ratios K G) := by
  rintro _ ⟨n,_,r,_,rfl⟩
  exact div_nonneg (by positivity) (by positivity)

theorem value_le {N r : ℕ} (hn : 0 < N) (hr : r ∈ rankSet K G N) :
    fractionalHaemers K G ≤ (r:ℝ)/N :=
  csInf_le ⟨_,lower_zero K G⟩ ⟨N,hn,r,hr,rfl⟩

end
end RankGap.Profiles
