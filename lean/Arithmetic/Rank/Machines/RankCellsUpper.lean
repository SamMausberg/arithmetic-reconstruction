import Arithmetic.Rank.Machines.RankCellsIntrinsic
import Arithmetic.Rank.Decidability.RankSigmaRootUpper

/-!
Uniform third-level upper bound for root predicates on all cells of any
partition satisfying the effectivity and convergence assumptions.
-/
namespace RankUniversal.Cells
open Filter Primrec Tape Graphs Postfix
open scoped Topology
noncomputable section

variable {g : GraphInput} {e : ℕ} {x : ℝ}

theorem root_test (h : Reaches g e x) (hc : Cofinal g)
    {f : ℝ → ℝ} (hf : Continuous f) :
    f x = 0 ↔ ∀ k : ℕ, ∃ i ≥ k, cell g i = e ∧ |f (gap g i)| < 1/(k+1:ℝ) := by
  constructor
  · intro h₀ k
    have hu : {y | |f y| < 1/(k+1:ℝ)} ∈ 𝓝 x :=
      hf.abs.continuousAt.preimage_mem_nhds
        (gt_mem_nhds (show |f x| < 1/(k+1:ℝ) by rw [h₀,abs_zero]; positivity))
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ hu)
    obtain ⟨i,hi,he⟩ := hc e (max N k)
    exact ⟨i,(le_max_right _ _).trans hi,he,hN i ((le_max_left _ _).trans hi) he⟩
  · intro h₀
    by_contra h'
    have hp := abs_pos.mpr h'
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
    have hu : {y | 1/(k+1:ℝ) < |f y|} ∈ 𝓝 x :=
      hf.abs.continuousAt.preimage_mem_nhds (lt_mem_nhds hk)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (h _ hu)
    obtain ⟨i,hi,he,hh⟩ := h₀ (max N k)
    have hn : 1/(k+1:ℝ) < |f (gap g i)| := hN i ((le_max_left _ _).trans hi) he
    have hl : 1/(((max N k):ℕ)+1:ℝ) ≤ 1/(k+1:ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_right N k))
    exact hn.not_ge (hh.le.trans hl)

def witness (u : ℕ) : Witness := (Tape.bot u,Tape.top u,[],[],[])

theorem witness_prim : Primrec witness :=
  Tape.bot_prim.pair (Tape.top_prim.pair (const ([],[],[])))

theorem witness_pos (u : ℕ) : 0 < (witness u).1 := bot_pos u

theorem witness_eq (u : ℕ) : ratio (witness u) = rat u := (rat_eq u).symm

variable {y : ℕ → ℝ}
theorem Partition.upper (h : Partition g y) {A : Type*} [Denumerable A]
    {P : ℝ → Prop} (r : RootTest A P) :
    SigmaThree (fun e => P (y e)) := by
  obtain ⟨a,ha,he⟩ := h.gaps
  let test (z : ((ℕ × A) × ℕ) × ℕ) :=
    r.ok z.1.1.2 ∧ z.1.2 ≤ z.2 ∧ cell g z.2 = z.1.1.1 ∧
    (0 < (witness (a z.2)).1 ∧ |r.fn z.1.1.2 (ratio (witness (a z.2)))| < 1/(z.1.2+1:ℝ))
  have ht : PrimrecPred test :=
    (r.valid.comp (snd.comp (fst.comp fst))).and
      ((nat_le.comp (snd.comp fst) snd).and
        ((Primrec.eq.comp (h.labels.comp snd) (fst.comp (fst.comp fst))).and
          (r.small.comp ((snd.comp (fst.comp fst)).pair ((snd.comp fst).pair
            (witness_prim.comp (ha.comp snd)))))))
  apply SigmaThree.of_prim ht
  intro e
  rw [r.correct]
  apply exists_congr
  intro u
  rw [root_test (h.converges e) h.infinite (r.cont u)]
  simp only [test,witness_eq,witness_pos,true_and,he]
  constructor
  · rintro ⟨hu,h⟩ k
    obtain ⟨i,hi⟩ := h k
    exact ⟨i,hu,hi⟩
  · intro h'
    refine ⟨(h' 0).choose_spec.1,?_⟩
    intro k
    obtain ⟨i,_,hi⟩ := h' k
    exact ⟨i,hi⟩

end
end RankUniversal.Cells
