import Arithmetic.Rank.Machines.RankTapeObjective
import Arithmetic.Rank.Machines.RankTapeEffective
import Arithmetic.Rank.Decidability.RankStrictTight
import Arithmetic.Rank.Profiles.RootInfimum

/-!
The exact normalized characteristic gap of one graph follows any
prescribed primitive-recursive sequence of quaternary truncations,
up to a common nondecreasing, divergent change of time.
-/
namespace RankUniversal.Tape
open RankGap.Graph922 Graphs Graphs.Strict
noncomputable section
universe u

section Translation
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3500000

theorem transfer {ι : Type} [Fintype ι] (p : Writer ι) :
    ∃ (g : GraphInput) (B : ℕ),
      ∀ (K : Type u) [Field K] (m : ℕ) [CharP K m] (k : ℕ),
        (∀ j ≥ k, p.digitAt m j = 0) →
          val K g = B - p.reward m k ∧ Attained K g := by
  let F := Polynomial.objective p
  obtain ⟨g,hg⟩ := Graphs.represents.{u} (NCPoly.Graph.graph F)
  refine ⟨g,NCPoly.Graph.base F + 1,?_⟩
  intro K _ m _ k h
  have hr : ratios K (NCPoly.Graph.graph F) = ratios K (Graphs.graph g) := by
    ext y
    simp only [ratios,Set.mem_setOf_eq,hg K]
  have hm := Polynomial.least p K m k h
  have ha := (NCPoly.Graph.attained F K hm.isGLB).mpr hm.1
  have hv := NCPoly.Graph.value F K hm.isGLB
  unfold fractionalHaemers at hv ha
  rw [hr] at ha hv
  refine ⟨hv.trans ?_,ha⟩
  rw [Nat.cast_add,Nat.cast_one,← add_sub_assoc]

end Translation

open Printer

structure Sample (g : GraphInput) (B : ℕ) (f : ℕ → ℕ) (a : ℕ → ℕ) : Prop where
  clock : Monotone f
  primitive : Primrec f
  bound : ∀ m, f m ≤ m-1
  unbounded : Filter.Tendsto f Filter.atTop Filter.atTop
  at_zero : ∀ (K : Type u) [Field K] [CharP K 0], val K g = B
  at_pos : ∀ (K : Type u) [Field K] (m : ℕ) [CharP K m], 0 < m →
    (4:ℝ)^m * (B - val K g) = (a (f m):ℝ)/4^(f m)
  attained : ∀ (K : Type u) [Field K], Attained K g

theorem sample {a : ℕ → ℕ} (ha : Primrec a) (h : ∀ i, a i < 4^i) :
    ∃ g B f, Sample.{u} g B f a := by
  obtain ⟨b,hb⟩ := digits ha
  obtain ⟨g₀,b₀,h₀⟩ := transfer.{u} (writer b 0)
  obtain ⟨g₁,b₁,h₁⟩ := transfer.{u} (writer b 1)
  obtain ⟨g₂,b₂,h₂⟩ := transfer.{u} (writer b 2)
  let g := join (join g₀ g₁) g₂
  let B := b₀+b₁+b₂
  have hs (K : Type u) [Field K] (m : ℕ) [CharP K m] :
      val K g = B - (reward hb 0 m + reward hb 1 m + reward hb 2 m) ∧ Attained K g := by
    obtain ⟨v₀,t₀⟩ := h₀ K m _ (stops hb 0 (by decide) m)
    obtain ⟨v₁,t₁⟩ := h₁ K m _ (stops hb 1 (by decide) m)
    obtain ⟨v₂,t₂⟩ := h₂ K m _ (stops hb 2 (by decide) m)
    unfold g B reward
    rw [sum_value,sum_value,sum_attained,sum_attained,v₀,v₁,v₂,Nat.cast_add,Nat.cast_add]
    exact ⟨by ring,⟨t₀,t₁⟩,t₂⟩
  refine ⟨g,B,index hb,index_mono hb,index_prim hb,fun m => latest_le _ (m-1),index_tendsto hb,?_,?_,?_⟩
  · intro K _ _
    simpa only [zero_reward,add_zero,sub_zero] using (hs K 0).1
  · intro K _ m _ hm
    rw [(hs K m).1,sub_sub_cancel]
    exact scaled_reward hb h m hm
  · intro K _
    exact (hs K (ringChar K)).2

end
end RankUniversal.Tape
