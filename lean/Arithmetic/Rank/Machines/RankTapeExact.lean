import Arithmetic.Rank.Machines.RankTapeFrames

/-!
A zero-error realization over any field with a sufficiently long scalar
tag. The count is exact at each truncation, including the empty prefix.
-/
namespace RankUniversal.Tape
open Module
open RankClock (count total)
noncomputable section
open scoped Classical

variable {ι I K : Type*} [Field K] {m k : ℕ} {p : Writer ι}
    [CharP K m] (l : Layout p.base k I) (t : Tag K k)

namespace Exact
variable [Fintype I]

theorem memory_full (j : ℕ) (x : I → K) : x ∈ (core l t m).memory j := by
  have hc (r : ℕ) (y : I → K) : y ∈ (core l t m).chunk r :=
    ⟨fun _ _ => Submodule.mem_top,Submodule.mem_top⟩
  induction j generalizing x with
  | zero => exact hc 0 x
  | succ j ih =>
    rw [Core.memory]
    exact ⟨hc _ _,ih _⟩

theorem reads (h : Mask p m l) : (core l t m).Reads := by
  intro x _ y _
  let v := ((model l t m).R (x,y)).1
  let u := (core l t m).u
  change u.bit (u.out v) = u.out v
  rw [← Finset.univ_sum_single v,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : ∃ z, l.read.dst z = Sum.inl i
  · obtain ⟨z,hz⟩ := hi
    have hl := l.read.label z
    rw [hz] at hl
    have ha := active_single l i (v i)
    rw [((p.base.emitting_iff (l.a i) z.1).mp hl).1] at ha
    have hs := (core l t m).correct m (level_active l t ha) (memory_full l t _ _)
    exact u.correct_one p hs.2 (h z i hz)
  · have hv : v i = 0 :=
      RankClock.route_miss _ l.read.dst (RankClock.joinPair (x,y)) _ hi
    simp [hv]

end Exact

include t in
theorem exact_reward (p : Writer ι) (m : ℕ) [CharP K m] :
    ∃ (s : Calendar.System p.schedule K (Fin (total k) → K)) (c : Core s),
      s.G = ⊤ ∧ c.E = ⊤ ∧ c.Reads ∧ c.score = 1-p.reward m k := by
  obtain ⟨l,hl,hm⟩ := layout_exists p m k
  let s := Exact.model l t m
  let c := Exact.core l t m
  refine ⟨s,c,rfl,rfl,Exact.reads l t hm,?_⟩
  have hz : c.loss = 0 := by
    have hg : s.G = ⊤ := rfl
    have he : c.E = ⊤ := rfl
    rw [Core.loss,Calendar.System.loss,he,hg,finrank_top,Nat.sub_self,zero_add]
  have hv : s.v 0 = p.readWidth m k 0 :=
    (Calendar.read_count l t (p.projects m)).trans hl
  have hp : 0 < total k := by unfold total; positivity
  have hpos : 0 < (total k:ℝ) := Nat.cast_pos.mpr hp
  rw [Core.score,Core.cost,hz,mul_zero,add_zero,Nat.cast_sub (s.v_bound 0),
    hv,p.read_zero,finrank_pi,Fintype.card_fin,div_eq_iff hpos.ne']
  ring

end
end RankUniversal.Tape
