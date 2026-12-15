import Arithmetic.Readers.StorageResidual

/-! Matching the integral loss allocation with the geometric enlargement. -/
noncomputable section
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def savedPairs (H P Q R X Y Z : Submodule K V) :=
  (rd H - rd P) + (rd H - rd Q) + (rd H - rd R) +
  (rd H - rd X) + (rd H - rd Y) + (rd H - rd Z)

structure Packed (H A B D E P Q R X Y Z : Submodule K V) : Prop where
  ab : Retained H A B P
  ad : Retained H A D Q
  ae : Retained H A E R
  bd : Retained H B D X
  be : Retained H B E Y
  de : Retained H D E Z
  gapA : gap H P Q R = 0
  gapB : gap H P X Y = 0
  gapD : gap H Q X Z = 0
  gapE : gap H R Y Z = 0

variable [FiniteDimensional K V]

lemma defectN_move (A B D E : Submodule K V) :
    defectN A E B D = defectN A B D E := by
  rw [defectN23,defectN34]

theorem pack_pairs {H A B D E : Submodule K V} (h : H = deep A B D E) :
    ∃ P Q R X Y Z : Submodule K V, Packed H A B D E P Q R X Y Z ∧
      dimV K V - rd H + totalRest A B D E - savedPairs H P Q R X Y Z ≤
        ⌈fourRate A B D E⌉₊ := by
  have hb := h.trans (deep12 A B D E)
  have had := h.trans (deep23 A B D E)
  have hae := (h.trans (deep34 A B D E)).trans (deep23 A B E D)
  have hd := had.trans (deep12 A D B E)
  have he := hae.trans (deep12 A E B D)
  have hbd := hb.trans (deep23 B A D E)
  have hbe := (hb.trans (deep34 B A D E)).trans (deep23 B A E D)
  have hde := (hd.trans (deep34 D A B E)).trans (deep23 D A E B)
  obtain ⟨u,v,w,x,y,z,up,vp,wp,xp,yp,zp,au,bu,du,eu,tu⟩ :=
    allocate (defectN A B D E) (defectN B A D E) (defectN D A B E) (defectN E A B D)
  have uu := pair_budget h up
  rw [defectN23 A B D E] at vp
  rw [←defectN_move A B D E] at wp
  rw [defectN23 B A D E, defectN23 D A B E] at xp
  rw [←defectN_move B A D E,defectN23 E A B D] at yp
  rw [←defectN_move D A B E,←defectN_move E A B D] at zp
  have tq := residual_trio hb
  have td := residual_trio hd
  have te := residual_trio he
  have gb := residual_gap hb
  have gd := residual_gap hd
  have ge := residual_gap he
  rw [residual_swap H B A] at tq gb
  rw [residual_swap H D A, residual_swap H D B] at td gd
  rw [residual_swap H E A, residual_swap H E B, residual_swap H E D] at te ge
  obtain ⟨P,Q,R,X,Y,Z,pu,pv,pw,px,py,pz,fa,fb,fd,fe⟩ :=
    six_enlarge (residual_trio h) tq td te u v w x y z uu
      (pair_budget had vp) (pair_budget hae wp) (pair_budget hbd xp)
      (pair_budget hbe yp) (pair_budget hde zp)
      (by rw [residual_gap h]; exact_mod_cast au)
      (by rw [gb]; exact_mod_cast bu)
      (by rw [gd]; exact_mod_cast du)
      (by rw [ge]; exact_mod_cast eu)
  refine ⟨P,Q,R,X,Y,Z,⟨pu.retained,pv.retained,pw.retained,px.retained,py.retained,
    pz.retained,fa,fb,fd,fe⟩,?_⟩
  unfold savedPairs
  rw [pu.codimension h,pv.codimension had,pw.codimension hae,px.codimension hbd,
    py.codimension hbe,pz.codimension hde]
  have target := losses_ceiling A B D E
  rw [←tu,base,← h,sixShares] at target
  simp only [Nat.cast_add] at target
  linarith only [target]

end ExactStorage
end
