import Arithmetic.Rank.Ternary.TriTransfer
import Arithmetic.Rank.Profiles.ProfileSquare

/-!
# Exact attainment spectra at three

All additive submonoids of the nonnegative integers occur, including
the zero monoid. The same switch records the full family of exact
cover sizes of a finite packing instance, including rainbow packings.
-/

open RankGap.Graph922 RankGap.Ternary
universe u

theorem RankGap.Ternary.node_nonempty (Γ E : Type*) : Nonempty (Node Γ E) :=
  ⟨.master .zero⟩

namespace Profile

theorem PolynomialProfile.switch {a : ℕ → ℕ} (h : PolynomialProfile.{u} a) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (G : SimpleGraph α),
      ∀ (K : Type u) [Field K], fractionalHaemers K G = 3 ∧
        ∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (3*N + if a N = 0 then 0 else 1) ∧
          (3*N ∈ rankSet K G N ↔ a N = 0) := by
  obtain ⟨α,m,n,_,_,_,F,hF⟩ := h
  exact ⟨Compile.Label F,inferInstance,node_nonempty _ _,Compile.G F,fun K _ =>
    ⟨Compile.value F K,fun N hn => Compile.transfer F K hn (hF K N hn)⟩⟩

theorem indicator_three (S : Set ℕ) (h0 : 0 ∈ S)
    (hadd : ∀ m ∈ S, ∀ n ∈ S, m+n ∈ S) :
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α) (G : SimpleGraph α),
      ∀ (K : Type u) [Field K], fractionalHaemers K G = 3 ∧
        ∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (3*N + indicator S N) ∧
          (3*N ∈ rankSet K G N ↔ N ∈ S) := by
  classical
  by_cases hp : ∃ k ∈ S, 0 < k
  · obtain ⟨α,hα,ne,G,hG⟩ := (indicator_profile.{u} S h0 hadd hp).switch
    refine ⟨α,hα,ne,G,fun K _ => ⟨(hG K).1,?_⟩⟩
    intro N hn
    obtain ⟨a,b⟩ := (hG K).2 N hn
    refine ⟨?_,b.trans indicator_zero⟩
    simp only [indicator_zero] at a
    exact a
  · refine ⟨Example94.Label,inferInstance,node_nonempty _ _,Example94.G,
      fun K _ => ⟨Example94.value K,?_⟩⟩
    intro N hn
    have h : N ∉ S := fun hx => hp ⟨N,hx,hn⟩
    have p := Example94.profile K hn
    refine ⟨by simpa [indicator,h] using p,?_⟩
    exact iff_of_false (fun e => Nat.not_succ_le_self _ (p.2 e)) h

theorem Family.switch {α β : Type} [Fintype α] [Fintype β] [DecidableEq α]
    (F : Family α β) :
    ∃ (γ : Type) (_ : Fintype γ) (_ : Nonempty γ) (G : SimpleGraph γ),
      ∀ (K : Type u) [Field K], fractionalHaemers K G = 3 ∧
        ∀ N : ℕ, 0 < N → IsLeast (rankSet K G N) (3*N + indicator {n | F.Covers n} N) ∧
          (3*N ∈ rankSet K G N ↔ F.Covers N) := by
  classical
  obtain ⟨γ,hγ,ne,G,hG⟩ := (packing_profile.{u} F).switch
  refine ⟨γ,hγ,ne,G,fun K _ => ⟨(hG K).1,?_⟩⟩
  intro N hn
  obtain ⟨a,b⟩ := (hG K).2 N hn
  refine ⟨?_,b.trans (F.gap_zero_iff_cover N)⟩
  simp only [F.gap_zero_iff_cover] at a
  simpa only [indicator,Set.mem_setOf_eq] using a

end Profile

namespace Rota

variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq α]
  {M : Matroid α} {c : α → ι}

/-- The scalar threshold of three asks exactly for a rainbow packing.
This equivalence by itself makes no assertion of existence. -/
theorem switch_square (hc : ∀ i, M.IsBase (fiber c i)) (hr : M.eRank = Fintype.card ι) :
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : SimpleGraph β),
      ∀ (K : Type u) [Field K],
        fractionalHaemers K G = 3 ∧
        (∀ N : ℕ, 0 < N → (3*N ∈ rankSet K G N ↔ (family M c).Covers N)) ∧
        (3 ∈ rankSet K G 1 ↔ RainbowPacking M c) := by
  obtain ⟨β,hβ,ne,G,hG⟩ := Profile.Family.switch.{u} (family M c)
  refine ⟨β,hβ,ne,G,fun K _ => ⟨(hG K).1,fun N hn => ((hG K).2 N hn).2,?_⟩⟩
  have h := ((hG K).2 1 Nat.one_pos).2
  exact h.trans (((family M c).gap_zero_iff_cover 1).symm.trans (one_hole_cost hc hr))

end Rota
