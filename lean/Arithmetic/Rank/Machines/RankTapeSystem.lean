import Arithmetic.Rank.Machines.RankTapeRouting
import Arithmetic.Rank.Fields.RankPrimeLower

/-!
The only history retained in the rank estimate is a single backward
chain of vectors. Pushes and pops need no enlargement of this chain.
-/
namespace RankUniversal.Tape
open Module LinearMap Calendar
noncomputable section
open scoped Classical

variable {ι K W : Type*} [Field K] [AddCommGroup W] [Module K W]
  {p : Writer ι}

def left (s : Calendar.System p.schedule K W) : End K W := s.U.comp (LinearMap.inl K W W)
def right (s : Calendar.System p.schedule K W) : End K W := (LinearMap.fst K W W).comp s.J

def route (s : Calendar.System p.schedule K W) (u : Pointers (End K W)) :=
  u.route (left s) (right s) s.Q (1-s.B p.publish) (1-s.B p.put) (1-s.B p.digit)

structure Core (s : Calendar.System p.schedule K W) where
  E : Submodule K W
  u : Pointers (End K W)
  init : ∀ x ∈ E, ∀ i, u.get i (s.P x) = (Pointers.init.get i : End K W) (s.P x)
  step : ∀ x ∈ E, ∀ i, u.get i (right s x) = (route s u).get i x

namespace Core
variable {s : Calendar.System p.schedule K W} (c : Core s)

def Reads : Prop := ∀ x ∈ c.E, ∀ y ∈ c.E,
  c.u.bit (c.u.out (s.R (x,y)).1) = c.u.out (s.R (x,y)).1

def chunk (j : ℕ) := orbit s.G s.Z (budget j) ⊓ c.E

def memory : ℕ → Submodule K W
  | 0 => c.chunk 0
  | j+1 => c.chunk (j+1) ⊓ (memory j).comap (left s)

theorem memory_le (j : ℕ) : c.memory j ≤ c.chunk j := by
  cases j
  · exact le_rfl
  · rw [memory]
    exact inf_le_left

theorem flag_on_good {m j : ℕ} {x : W} (h : x ∈ s.good (p.projects m) j) (i : ι) :
    (1-s.B i) x = pick (p.flag i j) x := by
  rw [sub_apply,End.one_apply,s.test_on_good (p.projects m) h]
  by_cases he : p.base.run j i = 0 <;> simp [Writer.flag,pick,he]

theorem correct (m : ℕ) [CharP K m] {j : ℕ} {x : W}
    (hx : x ∈ s.level j) (hm : x ∈ c.memory j) :
    x ∈ s.good (p.projects m) j ∧ c.u.Correct p m j x := by
  induction j generalizing x with
  | zero =>
    have hs : x ∈ s.clean 0 := ⟨hx,(c.memory_le _ hm).1⟩
    refine ⟨s.initial_good (p.projects m) hs,c.u.begin_correct p ((c.u.init_iff).mp ?_)⟩
    simpa only [s.initial hs] using c.init x (c.memory_le _ hm).2
  | succ j ih =>
    have hs : x ∈ s.clean (j+1) := ⟨hx,(c.memory_le _ hm).1⟩
    have hz := (s.clean (j+1)).zero_mem
    have hb : right s (left s x) = x := congrArg Prod.fst (s.back hs hz)
    rw [memory] at hm
    have hy : left s x ∈ c.memory j := hm.2
    obtain ⟨hg,hu⟩ := ih (s.into hs hz) hy
    refine ⟨(s.transfer_good (p.projects m) hs hz hg).1,c.u.advance p hu ?_ ?_⟩
    · intro h
      change left s x = 0 at h
      rw [h,map_zero] at hb
      exact hb.symm
    · have hq : s.Q (left s x) = pick (m ∣ j+1) (left s x) := by
        by_cases hh : m ∣ j+1 <;> simpa only [pick,hh,ite_true,ite_false] using s.event_on_good (p.projects m) hg
      have ha := (c.u.step_iff p (left s) (right s) s.Q _ _ _ hq
        (flag_on_good hg p.publish) (flag_on_good hg p.put) (flag_on_good hg p.digit)
        hu.seen).mp (c.step _ (c.memory_le _ hy).2)
      rwa [hb] at ha

end Core
end
end RankUniversal.Tape
