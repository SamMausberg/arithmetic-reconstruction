import Arithmetic.Rank.Profiles.RootInfimum
import Arithmetic.Rank.Profiles.ProfileSquare

/-!
# Realization of attained subadditive integer profiles, packing deficits,
and specific instances of Rota's problem
-/
open RankGap.Graph922 NCPoly
noncomputable section
universe u
namespace Profile

/-- One graph before all fields and positive block sizes. -/
def GraphProfile (a : ℕ → ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (b : ℕ),
    ∀ (K : Type u) [Field K] (N : ℕ), 0 < N →
      IsLeast (rankSet K G N) (b*N + a N)

theorem PolynomialProfile.graph {a : ℕ → ℕ} (h : PolynomialProfile.{u} a) :
    GraphProfile.{u} a := by
  obtain ⟨α,m,n,_,_,_,F,hF⟩ := h
  exact ⟨Graph.Nodes F, inferInstance, Graph.graph F, Graph.base F,
    fun K _ N hn => Graph.transfer F K (hF K N hn)⟩

theorem subadditive_graph {a : ℕ → ℕ} (ha : Subadd a) (h : ∃ k, Optimal a k) :
    GraphProfile.{u} a := (subadditive_profile ha h).graph

theorem Family.graph {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (F : Family α β) : GraphProfile.{u} F.gap := F.packing_profile.graph

theorem constant_ratio {α : Type*} [Fintype α] {G : SimpleGraph α}
    {K : Type*} [Field K] {k b : ℕ} {a : ℕ → ℕ}
    (h : ∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (b*N + a N))
    (hk : Optimal a k) :
    IsLeast (ratios K G) (b + (a k:ℝ)/k) := by
  refine ⟨⟨k,hk.1,_,(h k hk.1).1,(Graph.translate_div _ _ _ hk.1).symm⟩,?_⟩
  rintro _ ⟨n,hn,r,hr,rfl⟩
  have le : (a k:ℝ)/k ≤ (a n:ℝ)/n :=
    (div_le_div_iff₀ (Nat.cast_pos.mpr hk.1) (Nat.cast_pos.mpr hn)).mpr
      (by exact_mod_cast hk.2 n)
  apply (add_le_add_left le (b:ℝ)).trans
  rw [← Graph.translate_div _ _ _ hn]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr ((h n hn).2 hr)) (Nat.cast_nonneg _)

theorem indicator_graph (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ m ∈ S, ∀ n ∈ S, m+n ∈ S) (hne : ∃ k ∈ S, 0 < k) :
    ∃ (α : Type) (_ : Fintype α) (G : SimpleGraph α) (b : ℕ),
      ∀ (K : Type u) [Field K], fractionalHaemers K G = b ∧
        ∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (b*N + indicator S N) ∧
          (b*N ∈ rankSet K G N ↔ N ∈ S) := by
  obtain ⟨α,_,G,b,hG⟩ := (indicator_profile.{u} S h0 hadd hne).graph
  obtain ⟨k,hk,hp⟩ := hne
  refine ⟨α,inferInstance,G,b,?_⟩
  intro K _
  constructor
  · have ht : Optimal (indicator S) k :=
      ⟨hp,by intro n; rw [indicator_zero.mpr hk, zero_mul]; exact Nat.zero_le _⟩
    have hg := constant_ratio (hG K) ht
    rw [indicator_zero.mpr hk, Nat.cast_zero, zero_div, add_zero] at hg
    exact hg.csInf_eq
  · intro N hn
    refine ⟨hG K N hn, ?_⟩
    rw [← indicator_zero (S:=S)]
    constructor
    · intro h
      have hh := (hG K N hn).2 h
      omega
    · intro h
      have hh := (hG K N hn).1
      rwa [h, Nat.add_zero] at hh

end Profile

namespace Rota
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]
  {M : Matroid α} {c : α → ι}

/-- One graph recovers both the entire discrepancy and the zero-defect question.
The proof requires no conjecture about the existence of a packing. -/
theorem graph_square (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRank = Fintype.card ι) :
    ∃ (β : Type) (_ : Fintype β) (G : SimpleGraph β) (b : ℕ),
      ∀ (K : Type u) [Field K],
        (∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (b*N + (family M c).gap N)) ∧
        (∀ N : ℕ, 0 < N → (b*N ∈ rankSet K G N ↔ (family M c).Covers N)) ∧
        (b ∈ rankSet K G 1 ↔ RainbowPacking M c) := by
  obtain ⟨β,_,G,b,hG⟩ := Profile.Family.graph.{u} (family M c)
  refine ⟨β,inferInstance,G,b,?_⟩
  intro K _
  have hh (N : ℕ) (hn : 0 < N) :
      b*N ∈ rankSet K G N ↔ (family M c).gap N = 0 := by
    constructor
    · intro h
      have he := (hG K N hn).2 h
      omega
    · intro h
      have he := (hG K N hn).1
      rwa [h,Nat.add_zero] at he
  refine ⟨hG K,fun N hn => (hh N hn).trans ((family M c).gap_zero_iff_cover N),?_⟩
  simpa only [Nat.mul_one] using (hh 1 Nat.one_pos).trans (one_hole_cost hc hr)

end Rota
end
