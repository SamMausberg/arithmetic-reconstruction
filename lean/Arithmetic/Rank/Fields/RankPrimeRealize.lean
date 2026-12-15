import Arithmetic.Rank.Fields.RankPrimeTransfer

/-!
Uniform realization of an arbitrary Σ²₀ set on the prime characteristics.
The same graph has strictly decreasing, rapidly convergent, uniformly
primitive-recursively approximable values along the increasing primes.
-/
namespace RankUniversal.Calendar
open RankGap.Graph922 Search
noncomputable section

theorem Profile.replace {K : Type*} [Field K] {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {D : SimpleGraph W} {x : ℝ} {H : Prop}
    (h : Profile K G x H) (hr : ∀ n, rankSet K G n = rankSet K D n) :
    Profile K D x H := by
  have he : ratios K G = ratios K D := by
    ext y
    simp only [ratios,Set.mem_setOf_eq,hr]
  exact ⟨by rw [←h.value,fractionalHaemers,fractionalHaemers,he],
    by rw [←he]; exact h.attained, h.rational,h.algebraic,h.exceptional⟩

universe u

structure Spectrum (s : Graphs.GraphInput) (P : ℕ → Prop) (x : ℕ → ℝ) (y : ℝ) : Prop where
  at_zero : ∀ (K : Type u) [Field K] [CharP K 0], Profile K (Graphs.graph s) y False
  at_prime : ∀ n (K : Type u) [Field K] [CharP K (prime n)],
    Profile K (Graphs.graph s) (x n) (P n)
  decreasing : StrictAnti x
  bound : ∀ n, 1/4^(cutoff (prime n)+1) ≤ x n - y ∧ x n - y ≤ 1/(3*4^cutoff (prime n))
  effective : ∃ f, Primrec₂ f ∧ Approximates f x

theorem realize {P : ℕ → Prop} (hp : SigmaTwo P) :
    ∃ s x y, Spectrum.{u} s P x y := by
  obtain ⟨c,hc⟩ := selects hp
  let b := search c
  let p := program b
  let y := (offset p:ℝ)+(1-(initial b).value)
  let x (n : ℕ) := (offset p:ℝ)+(1-(positive b (prime n)).value)
  obtain ⟨s,hs⟩ := Graphs.represents.{u} (graph p)
  refine ⟨s,x,y,?_,?_,?_,?_,?_⟩
  · intro K _ _
    apply Profile.replace _ (hs K)
    exact transfer p (project_zero b) K
      (iff_false_intro (mt (Machine.slow_quiet _).mp (zero_infinite b)))
      (Machine.slow_sparse _)
  · intro n K _ _
    apply Profile.replace _ (hs K)
    exact transfer p (project b (prime_prime n)) K (hc n) (Machine.slow_sparse _)
  · intro i j h
    have hl := strictly_growing c (prime_prime i).two_le
      (Nat.nth_strictMono Nat.infinite_setOf_prime h)
    exact add_lt_add_left (sub_lt_sub_left hl 1) _
  · intro n
    change _ ≤ ((offset p:ℝ)+_) - ((offset p:ℝ)+_) ∧
      ((offset p:ℝ)+_) - ((offset p:ℝ)+_) ≤ _
    rw [add_sub_add_left_eq_sub,sub_sub_sub_cancel_left]
    exact sharp_gap c (prime_prime n).two_le
  · let g := b.approximant (fun _ => offset p)
    refine ⟨fun n k => g (prime n - 2) k,?_,?_⟩
    · exact Primrec₂.mk ((b.approximant_prim (Primrec.const _)).comp
        (Primrec.nat_sub.comp (prime_prim.comp Primrec.fst) (Primrec.const _)) Primrec.snd)
    · exact fun n k => b.approximation (fun _ => offset p) (prime n - 2) k

end
end RankUniversal.Calendar
