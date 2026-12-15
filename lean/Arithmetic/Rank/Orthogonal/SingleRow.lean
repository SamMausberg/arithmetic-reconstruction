import Arithmetic.Rank.Ternary.TriShift

/-!
# A polynomial block row with minimum rank one

Put the parity class containing the last coordinate first. The two
residual maps now have image in the same line. The right inverse of
the signed shift is chosen to vanish at the last coordinate.
-/

namespace RankGap.Orthogonal

open Module LinearMap Transfer Ternary.Shift
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def row (a c t s b : End K V) : (V × V) × (V × V) →ₗ[K] V :=
  ((t*a - a*a*t).coprod (s*t-1)).coprod
    ((c*(a*a) - a*a*c).coprod ((c*a-a*c)*b-1))

theorem row_pos [FiniteDimensional K V] [Nontrivial V] (a c t s b : End K V) :
    1 ≤ rk (row a c t s b) := by
  apply Nat.pos_of_ne_zero
  intro hz
  have he : row a c t s b = 0 :=
    range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  have ha : t*a = a*a*t := by
    apply sub_eq_zero.mp
    ext x
    simpa only [row,coprod_apply,map_zero,add_zero,zero_apply] using
      LinearMap.congr_fun he ((x,0),(0,0))
  have hh : s*t = 1 := by
    apply sub_eq_zero.mp
    ext x
    simpa only [row,coprod_apply,map_zero,add_zero,zero_add,zero_apply] using
      LinearMap.congr_fun he ((0,x),(0,0))
  have hc : c*(a*a) = a*a*c := by
    apply sub_eq_zero.mp
    ext x
    simpa only [row,coprod_apply,map_zero,add_zero,zero_add,zero_apply] using
      LinearMap.congr_fun he ((0,0),(x,0))
  have hb : (c*a-a*c)*b = 1 := by
    apply sub_eq_zero.mp
    ext x
    simpa only [row,coprod_apply,map_zero,add_zero,zero_add,zero_apply] using
      LinearMap.congr_fun he ((0,0),(0,x))
  have h := commutes_of_commutes_square K a c t s ha hh (LinearMap.mul_eq_one_comm.mp hh) hc
  rw [h,sub_self,zero_mul] at hb
  exact zero_ne_one hb

variable (N : ℕ)

/-- The position of i in the list with the parity class of N-1 first. -/
def position (i : Fin N) : Fin N :=
  ⟨if i.val % 2 = (N-1)%2 then i.val/2 else (N+1)/2 + i.val/2, by split <;> omega⟩

theorem position_injective : Function.Injective (position N) := by
  intro i j he
  have h := congrArg Fin.val he
  simp only [position] at h
  split_ifs at h <;> apply Fin.ext <;> omega

variable (K) in
def permute : Vec K N ≃ₗ[K] Vec K N := by
  let f := LinearMap.pi (fun i : Fin N => (LinearMap.proj (position N i) : Vec K N →ₗ[K] K))
  have h : Function.Injective f := by
    intro x y he
    funext i
    obtain ⟨j,rfl⟩ := Finite.surjective_of_injective (position_injective N) i
    exact congrFun he j
  exact LinearEquiv.ofBijective f ⟨h, LinearMap.surjective_of_injective h⟩

variable (K) in
def back : End K (Vec K N) := LinearMap.pi fun i =>
  if i.val = 0 then 0 else (LinearMap.proj i).comp (B K N)

variable (K) in
theorem back_apply (x : Vec K N) (i : Fin N) :
    back K N x i = if i.val = 0 then 0 else B K N x i := by
  simp only [back,LinearMap.pi_apply]
  split <;> rfl

variable (K)

theorem move (x : Vec K N) (i : Fin N) :
    (permute K N) x i = x (position N i) := rfl

theorem shift_away (x : Vec K N) (i : Fin N) (hi : i.val ≠ N-1) :
    ((permute K N).toLinearMap * A K N) x i =
      (A K N * A K N * (permute K N).toLinearMap) x i := by
  rw [End.mul_apply,End.mul_apply,LinearEquiv.coe_coe,move,A_apply,A2_apply]
  by_cases h : i.val+2 < N
  · have step : (position N i).val+1 = (position N ⟨i.val+2,h⟩).val := by
      simp only [position]
      split_ifs <;> omega
    have t : (position N i).val+1 < N := step ▸ (position N ⟨i.val+2,h⟩).isLt
    rw [dif_pos t,dif_pos h,move]
    exact congrArg x (Fin.ext step)
  · have t : ¬ (position N i).val+1 < N := by
      simp only [position]
      split <;> omega
    rw [dif_neg t,dif_neg h]

theorem sign_away (x : Vec K N) (i : Fin N) (hi : i.val ≠ N-1) :
    ((C K N * A K N - A K N * C K N) * back K N) x i = x i := by
  have hu : i.val+1 < N := by omega
  rw [End.mul_apply,LinearMap.sub_apply,Pi.sub_apply,End.mul_apply,End.mul_apply,
    C_apply,A_apply,A_apply,dif_pos hu,dif_pos hu,C_apply]
  by_cases e : i.val%2 = 0
  · simp [back_apply,B_apply,e,show (i.val+1)%2=1 by omega]
  · simp [back_apply,B_apply,e,show (i.val+1)%2=0 by omega]

def witness := row (A K N) (C K N) (permute K N).toLinearMap
  (permute K N).symm.toLinearMap (back K N)

theorem single_line (x) (i : Fin N) (hi : i.val ≠ N-1) :
    witness K N x i = 0 := by
  have hs : (permute K N).symm.toLinearMap * (permute K N).toLinearMap = 1 := by
    apply LinearMap.ext
    exact (permute K N).symm_apply_apply
  simp only [witness,row,hs,C_sq,sub_self,zero_apply,coprod_apply,add_zero,
    Pi.add_apply,LinearMap.sub_apply,Pi.sub_apply,End.one_apply,zero_add]
  rw [shift_away K N _ _ hi,sign_away K N _ _ hi,sub_self,sub_self,add_zero]

theorem witness_rank (hn : 0 < N) : rk (witness K N) = 1 := by
  let z : Fin N := ⟨N-1, by omega⟩
  letI : Nonempty (Fin N) := ⟨z⟩
  apply le_antisymm _ (row_pos _ _ _ _ _)
  let L := LinearMap.single K (fun _ : Fin N => K) z
  let P := (LinearMap.proj z : Vec K N →ₗ[K] K).comp (witness K N)
  have h : witness K N = L.comp P := by
    apply LinearMap.ext
    intro x
    funext i
    by_cases hi : i = z
    · simp [hi,L,P]
    · have ne : i.val ≠ N-1 := fun h => hi (Fin.ext h)
      simp [L,P,hi,single_line K N x i ne]
  change rk (witness K N) ≤ 1
  rw [h]
  exact (rk_comp_right _ _).trans ((rk_codomain _).trans_eq (finrank_self K))

end
end RankGap.Orthogonal
