import Arithmetic.Rank.Fields.RankPrimeDecode

/-!
Recover individual blocks of a register system and verify the common
residual column.
-/
namespace RankUniversal.Calendar.Polynomial
open NCPoly LinearMap Module
open RankClock.Polynomial (decompose_first decompose_second)
noncomputable section

variable {ι K W : Type*} {p : Schedule ι} [Field K] [AddCommGroup W] [Module K W]

def encode (s : System p K W) : Letter ι → End K W
  | .O => s.O
  | .Q => s.Q
  | .Q' => s.Q'
  | .A => s.A
  | .P => s.P
  | .H => s.H
  | .Y => s.Y
  | .Z => s.Z
  | .Z' => s.Z'
  | .F => s.F
  | .V => s.V
  | .X i => s.X i
  | .B i => s.B i
  | .C i => s.C i
  | .D => s.D
  | .L => s.L
  | .T => s.T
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

set_option maxHeartbeats 4000000 in
theorem encode_good (s : System p K W) : s.G ≤ common (rel p) (encode s) := by
  intro x hx
  have hz := s.G.zero_mem
  rw [mem_common]
  intro i
  cases i <;>
    simp only [rel,e,eval_add,eval_sub,eval_mul,eval_var,eval_one,eval_transition,encode,
      LinearMap.sub_apply,LinearMap.add_apply,End.mul_apply,End.one_apply,
      LinearMap.comp_apply,LinearMap.inl_apply,LinearMap.inr_apply,
      LinearMap.fst_apply,LinearMap.snd_apply,sub_eq_zero,
      decompose_first,decompose_second]
  · exact s.inv x hx
  · exact s.weightInv x hx
  · exact s.kill x hx
  · exact s.detect x hx
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.start x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.start 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.start x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.start 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.undo x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.undo 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.undo x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.undo 0 hz x hx)
  · simpa only [map_zero,sub_zero] using s.active x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.active 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.clock x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.clock 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.weightClock x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.weightClock 0 hz x hx
  · exact s.init _ x hx
  · exact s.test _ x hx
  · exact s.test' _ x hx
  · exact congrArg Prod.fst (s.step _ x hx)
  · exact congrArg Prod.snd (s.step _ x hx)
  · exact s.initO x hx
  · exact congrArg Prod.fst (s.stepO x hx)
  · exact congrArg Prod.snd (s.stepO x hx)
  · exact s.hitO x hx
  · exact s.missO x hx
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readUndo x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readUndo 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readUndo x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readUndo 0 hz x hx)
  · simpa only [map_zero,sub_zero] using s.readA x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.readA 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.readFirst x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.readFirst 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.readSecond x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.readSecond 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.readD x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.readD 0 hz x hx
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readClock x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readClock 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readClock x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readClock 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readWeight x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.readWeight 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readWeight x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.readWeight 0 hz x hx)
  · exact s.commP x hx
  · exact s.commB _ x hx
  · simpa only [map_zero,sub_zero] using s.commU x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.commU 0 hz x hx
  · simpa only [map_zero,sub_zero] using s.commF x hx 0 hz
  · simpa only [map_zero,sub_zero] using s.commF 0 hz x hx
  · exact congrArg Prod.fst (s.commJ x hx)
  · exact congrArg Prod.snd (s.commJ x hx)
  · exact s.commT x hx
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.commR x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.fst (s.commR 0 hz x hx)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.commR x hx 0 hz)
  · simpa only [map_zero,sub_zero] using congrArg Prod.snd (s.commR 0 hz x hx)

theorem encode_target (s : System p K W) :
    common target (encode s) = s.reader 0 := target_eq p _

end
end RankUniversal.Calendar.Polynomial
