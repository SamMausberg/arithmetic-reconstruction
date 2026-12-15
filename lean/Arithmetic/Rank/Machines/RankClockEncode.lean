import Arithmetic.Rank.Machines.RankClockDecode

/-!
An arbitrary linear-map model supplies 26 scalar blocks. Every vector of
its good subspace belongs to the common kernel of their 36 residuals.
-/
namespace RankClock.Polynomial
open NCPoly LinearMap Module
noncomputable section
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]

def encode (s : System K W) : Letter → End K W
  | .A => s.A
  | .P => s.P
  | .H => s.H
  | .Z => s.Z
  | .X => s.X
  | .B => s.B
  | .C => s.C
  | .Q => s.Q
  | .D => s.D
  | .L => s.L
  | .S₀ => s.S.comp (inl K W W)
  | .S₁ => s.S.comp (inr K W W)
  | .I₀ => (fst K W W).comp s.S'
  | .I₁ => (snd K W W).comp s.S'
  | .U₀ => s.U.comp (inl K W W)
  | .U₁ => s.U.comp (inr K W W)
  | .J₀ => (fst K W W).comp s.J
  | .J₁ => (snd K W W).comp s.J
  | .R₀₀ => (fst K W W).comp (s.R.comp (inl K W W))
  | .R₀₁ => (fst K W W).comp (s.R.comp (inr K W W))
  | .R₁₀ => (snd K W W).comp (s.R.comp (inl K W W))
  | .R₁₁ => (snd K W W).comp (s.R.comp (inr K W W))
  | .M₀₀ => (fst K W W).comp (s.M.comp (inl K W W))
  | .M₀₁ => (fst K W W).comp (s.M.comp (inr K W W))
  | .M₁₀ => (snd K W W).comp (s.M.comp (inl K W W))
  | .M₁₁ => (snd K W W).comp (s.M.comp (inr K W W))

theorem decompose_first (f : End K (W × W)) (x : W × W) :
    (f (x.1,0)).1 + (f (0,x.2)).1 = (f x).1 := by
  have h : f (x.1,0) + f (0,x.2) = f x := by rw [← map_add]; simp
  exact congrArg Prod.fst h

theorem decompose_second (f : End K (W × W)) (x : W × W) :
    (f (x.1,0)).2 + (f (0,x.2)).2 = (f x).2 := by
  have h : f (x.1,0) + f (0,x.2) = f x := by rw [← map_add]; simp
  exact congrArg Prod.snd h

set_option maxHeartbeats 2400000 in
theorem encode_good (s : System K W) : s.G ≤ common rel (encode s) := by
  intro x hx
  have hz := s.G.zero_mem
  rw [mem_common]
  intro i
  cases i <;>
    simp only [rel,e,eval_add,eval_sub,eval_mul,eval_var,eval_one,encode,
      LinearMap.sub_apply,LinearMap.add_apply,End.mul_apply,End.one_apply,
      LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,sub_eq_zero,
      decompose_first,decompose_second]
  · exact s.kill x hx
  · exact s.detect x hx
  · exact congrArg Prod.fst (s.start x hx 0 hz)
  · simpa only [map_zero] using congrArg Prod.fst (s.start 0 hz x hx)
  · simpa only [map_zero] using congrArg Prod.snd (s.start x hx 0 hz)
  · exact congrArg Prod.snd (s.start 0 hz x hx)
  · exact congrArg Prod.fst (s.undo x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.undo 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.undo x hx 0 hz)
  · exact congrArg Prod.snd (s.undo 0 hz x hx)
  · exact s.active x hx 0 hz
  · exact s.active 0 hz x hx
  · simpa only [map_zero] using s.clock x hx 0 hz
  · simpa only [map_zero] using s.clock 0 hz x hx
  · exact s.initX x hx
  · exact s.initB x hx
  · exact s.test x hx
  · exact s.test' x hx
  · exact congrArg Prod.fst (s.stepX x hx)
  · exact congrArg Prod.snd (s.stepX x hx)
  · exact congrArg Prod.fst (s.stepB x hx)
  · exact congrArg Prod.snd (s.stepB x hx)
  · exact congrArg Prod.fst (s.readUndo x hx 0 hz)
  · simpa only [map_zero] using congrArg Prod.fst (s.readUndo 0 hz x hx)
  · simpa only [map_zero] using congrArg Prod.snd (s.readUndo x hx 0 hz)
  · exact congrArg Prod.snd (s.readUndo 0 hz x hx)
  · exact s.readA x hx 0 hz
  · exact s.readA 0 hz x hx
  · exact s.readQ x hx 0 hz
  · exact s.readQ 0 hz x hx
  · exact s.readD x hx 0 hz
  · exact s.readD 0 hz x hx
  · simpa only [map_zero] using congrArg Prod.fst (s.readClock x hx 0 hz)
  · simpa only [map_zero] using congrArg Prod.fst (s.readClock 0 hz x hx)
  · simpa only [map_zero] using congrArg Prod.snd (s.readClock x hx 0 hz)
  · simpa only [map_zero] using congrArg Prod.snd (s.readClock 0 hz x hx)

theorem encode_target (s : System K W) :
    common target (encode s) = s.reader 0 := target_eq _

end
end RankClock.Polynomial
