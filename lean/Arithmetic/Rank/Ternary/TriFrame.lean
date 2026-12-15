import Arithmetic.Rank.Orientation.RigAgreement
import Arithmetic.Rank.Profiles.RootJoin

/-!
# A three-axis frame at exact rank

At rank 3N the local quantitative estimates are equalities. A final
reflection on the third axis removes its minus sign on the transpose
summand. Thus all three axes are available for computations, with no
extra blank coordinate.
-/

namespace RankGap.Ternary

open Module Transfer Decoder Label Vertex

noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]

theorem rank0 [FiniteDimensional K W] {f : V →ₗ[K] W} (h : rk f = 0) : f = 0 :=
  LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

theorem exact0 [FiniteDimensional K W] {f g : V →ₗ[K] W} (h : Near f g 0) : f = g :=
  sub_eq_zero.mp (rank0 (Nat.eq_zero_of_le_zero h))

theorem third {i j : Axis} (h : i ≠ j) : ∃ k, j ≠ k ∧ i ≠ k :=
  (by decide : ∀ a b : Axis, a ≠ b → ∃ c, b ≠ c ∧ a ≠ c) i j h

theorem full [FiniteDimensional K W] (F : RawFrame K V W)
    (hd : finrank K W = 3 * finrank K V) : baseSum F = 1 := by
  have t : (F.v (p 0)).triple (F.v (p 1)) (F.v (p 2)) :=
    ⟨⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩,
      ⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩,F.pp _ _ (by decide),F.pp _ _ (by decide)⟩
  obtain ⟨b,r⟩ := triple_id_rank t
  have h := rk_complement b
  rw [r,hd] at h
  exact (sub_eq_zero.mp (rank0 (Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)))).symm

def whole [FiniteDimensional K W] (F : RawFrame K V W)
    (hd : finrank K W = 3 * finrank K V) : Window K V W 0 where
  toRawFrame := F
  H := 1
  HH := one_mul _
  gap := by simp
  outside := by intro l; rw [full F hd,sub_self,zero_mul,mul_zero]; exact ⟨rfl,rfl⟩

/-- Standard form of all R and C idempotents in one exact frame. -/
structure Coordinates (F : RawFrame K V W) where
  e : Axis → Vertex K V W
  s : Split K V
  agree : ∀ i, (e i).P = (F.v (p i)).P
  off : ∀ i j, i ≠ j → (e i).forbids (e j)
  total : (e 0).P + (e 1).P + (e 2).P = 1
  R : ∀ i j, i ≠ j → (F.v (r i j)).P = (e i).P + cross (e i) (e j) s.p s.q
  C : ∀ i j, i ≠ j → (F.v (c i j)).P = (e i).P - cross (e j) (e i) s.p s.q

namespace Reflect

variable (s : Split K V)

def signMap (i : Axis) : End K V := s.p + signed i s.q

theorem sign_sq (i : Axis) : signMap s i * signMap s i = 1 := by
  by_cases h : i = 2 <;>
    simp [signMap,signed,h,add_mul,mul_add,s.pp,s.pq,s.qp,s.qq,s.pqsum]

def change (i : Axis) : V ≃ₗ[K] V :=
  LinearEquiv.ofInvolutive (signMap s i)
    (fun x => congrArg (fun f : End K V => f x) (sign_sq s i))

def axis (a : Axis → Vertex K V W) (i : Axis) := (a i).move (change s i)

theorem sign_p (i j : Axis) : signMap s i * s.p * signMap s j = s.p := by
  by_cases h : i = 2 <;> by_cases k : j = 2 <;>
    simp [signMap,signed,h,k,add_mul,mul_add,s.pp,s.pq,s.qp]

theorem sign_q (i j : Axis) :
    signMap s j * s.q * signMap s i = signed i (signed j s.q) := by
  by_cases h : i = 2 <;> by_cases k : j = 2 <;>
    simp [signMap,signed,h,k,add_mul,mul_add,s.pq,s.qp,s.qq]

theorem cross_axis (a : Axis → Vertex K V W) (i j : Axis) :
    cross (axis s a i) (axis s a j) s.p s.q =
      cross (a i) (a j) s.p (signed i (signed j s.q)) := by
  change cross (a i) (a j) (signMap s i * s.p * signMap s j)
    (signMap s j * s.q * signMap s i) = _
  rw [sign_p,sign_q]

end Reflect

namespace Whole

variable [FiniteDimensional K V] [FiniteDimensional K W] (F : Window K V W 0)

theorem allX {i j : Axis} (ij : i ≠ j) : F.X i j = F.X 2 0 := by
  have all : ∀ i j : Axis, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by decide
  have a := exact0 F.data_X
  have b := exact0 F.auxiliary_X
  have f {i j : Axis} (ne : i ≠ j) : F.X i j = F.X j i := by
    obtain ⟨_,jk,ik⟩ := third ne
    exact exact0 (F.flip_X ne jk ik)
  rcases all i j ij with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact a
  · exact f ij
  · exact (f ij).trans a
  · exact (f ij).trans b.symm
  · rfl
  · exact b.symm

theorem allY {i j : Axis} (ij : i ≠ j) :
    F.Y i j = signed i (signed j (1-F.X 2 0)) := by
  have h := exact0 (F.XY_signed (Ne.symm ij))
  rw [allX F (Ne.symm ij)] at h
  have e : signed i (F.Y i j) = signed j 1 - signed j (F.X 2 0) :=
    eq_sub_iff_add_eq'.mpr h
  have z : signed j 1 - signed j (F.X 2 0) = signed j (1-F.X 2 0) := by
    by_cases j2 : j = 2 <;> simp [signed,j2]; abel
  rw [z] at e
  rw [← e]
  by_cases i2 : i = 2 <;> simp [signed,i2]

theorem coordinates (hs : F.S = 1) : Nonempty (Coordinates F.toRawFrame) := by
  have pid := exact0 F.auxiliary_square
  obtain ⟨rev⟩ := has_reversal _ pid
  let s : Split K V := ⟨F.X 2 0,pid,rev⟩
  let e := Reflect.axis s F.calibratedAxis
  have agree (i : Axis) : (e i).P = F.P i :=
    (move_P _ _).trans (F.calibrated_P i)
  have core {i j : Axis} (ne : i ≠ j) : F.D i j = cross (e i) (e j) s.p s.q := by
    obtain ⟨_,jk,ik⟩ := third ne
    rw [← exact0 (F.near_cores ne jk ik),Window.cores,allX F ne,allY F ne]
    exact (Reflect.cross_axis s _ i j).symm
  refine ⟨⟨e,s,agree,?_,?_,?_,?_⟩⟩
  · intro i j ne x
    change (Reflect.change s i).symm
      ((F.calibratedAxis i).L ((F.calibratedAxis j).Q (Reflect.change s j x))) = 0
    rw [F.calibrated_off i j ne,map_zero]
  · rw [agree,agree,agree,F.permute 0 1 2 (by decide) (by decide) (by decide),hs]
  · intro i j ne
    rw [agree,← core ne,Window.D,add_sub_cancel]
  · intro i j ne
    obtain ⟨_,ik,jk⟩ := third (Ne.symm ne)
    rw [agree,← core (Ne.symm ne)]
    exact exact0 (F.getC (Ne.symm ne) ik jk)

end Whole

theorem coordinates [FiniteDimensional K V] [FiniteDimensional K W]
    (F : RawFrame K V W) (hd : finrank K W = 3 * finrank K V) :
    Nonempty (Coordinates F) :=
  Whole.coordinates (whole F hd) (full F hd)

end
end RankGap.Ternary
