import Arithmetic.Rank.Ternary.TriFrame
import Arithmetic.Rank.Orientation.RigCorners

/-!
# A stable three-axis coordinate chart

Repair the common idempotent once. The same sign correction works on
all six directed pairs, at a cost of at most 10,000 times the excess
dimension. The estimate concerns general oblique idempotents.
-/

namespace RankGap.Ternary.Stable

open Module Transfer Decoder Label Vertex

noncomputable section

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {d : ℕ}

structure Chart (F : RawFrame K V W) (d : ℕ) where
  e : Axis → Vertex K V W
  s : Split K V
  agree : ∀ i, (e i).P = (F.v (p i)).P
  off : ∀ i j, i ≠ j → (e i).forbids (e j)
  total : Near ((e 0).P + (e 1).P + (e 2).P) 1 d
  R : ∀ i j, i ≠ j → Near (F.v (r i j)).P ((e i).P + cross (e i) (e j) s.p s.q) d
  C : ∀ i j, i ≠ j → Near (F.v (c i j)).P ((e i).P - cross (e j) (e i) s.p s.q) d

namespace AxisRepair

variable [FiniteDimensional K V] [FiniteDimensional K W] (F : Window K V W d)

theorem allX {i j : Axis} (ij : i ≠ j) : Near (F.X i j) (F.X 2 0) (3094*d) := by
  have all : ∀ i j : Axis, i ≠ j →
      (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 0) ∨
      (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) := by decide
  have f {i j : Axis} (ne : i ≠ j) : Near (F.X i j) (F.X j i) (1012*d) := by
    obtain ⟨_,jk,ik⟩ := third ne
    exact F.flip_X ne jk ik
  rcases all i j ij with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact F.data_X.mono (by omega)
  · exact (f ij).mono (by omega)
  · exact ((f ij).trans F.data_X).mono (by omega)
  · exact ((f ij).trans F.auxiliary_X.symm).mono (by omega)
  · exact (Near.refl _).mono (by omega)
  · exact F.auxiliary_X.symm.mono (by omega)

theorem allY {i j : Axis} (ij : i ≠ j) {z : End K V} (a : Near (F.X j i) z (4612*d)) :
    Near (F.Y i j) (signed i (signed j (1-z))) (5024*d) := by
  have h := F.XY_signed (Ne.symm ij)
  have h₁ : Near (signed i (F.Y i j)) (signed j (1-F.X j i)) (412*d) := by
    have b : signed j (1-F.X j i) = signed j 1 - signed j (F.X j i) := by
      by_cases j2 : j = 2 <;> simp [signed,j2]
      abel
    rw [b,Near,show signed i (F.Y i j) - (signed j 1 - signed j (F.X j i)) =
          signed j (F.X j i) + signed i (F.Y i j) - signed j 1 by abel]
    exact h
  have h₂ : Near (signed j (1-F.X j i)) (signed j (1-z)) (4612*d) := by
    have b : Near (1-F.X j i) (1-z) (4612*d) :=
      ((Near.refl _).sub a).mono (by omega)
    by_cases j2 : j = 2
    · simpa only [signed,if_pos j2] using b.neg
    · simpa only [signed,if_neg j2] using b
  have h₃ := (h₁.trans h₂).mono (show 412*d+4612*d ≤ 5024*d by omega)
  by_cases i2 : i = 2
  · simpa only [signed,if_pos i2,neg_neg] using h₃.neg
  · simpa only [signed,if_neg i2] using h₃

theorem chart (hs : Near F.S 1 d) : Nonempty (Chart F.toRawFrame (10000*d)) := by
  obtain ⟨z,id,hz⟩ := correct_projection (F.X 2 0)
  obtain ⟨rev⟩ := has_reversal _ id
  let s : Split K V := ⟨z,id,rev⟩
  let e := Reflect.axis s F.calibratedAxis
  have agree (i : Axis) : (e i).P = F.P i :=
    (move_P _ _).trans (F.calibrated_P i)
  have xp {i j : Axis} (ne : i ≠ j) : Near (F.X i j) s.p (4612*d) :=
    ((allX F ne).trans (hz.mono F.auxiliary_square.bound)).mono (by omega)
  have core {i j : Axis} (ne : i ≠ j) :
      Near (F.D i j) (cross (e i) (e j) s.p s.q) (9674*d) := by
    obtain ⟨_,jk,ik⟩ := third ne
    have a := F.near_cores ne jk ik
    have b := cross_near (F.calibratedAxis i) (F.calibratedAxis j) (xp ne)
      (allY F ne (xp (Ne.symm ne)))
    unfold e
    rw [Reflect.cross_axis]
    exact (a.symm.trans b).mono (by omega)
  refine ⟨⟨e,s,agree,?_,?_,?_,?_⟩⟩
  · intro i j ne x
    change (Reflect.change s i).symm
      ((F.calibratedAxis i).L ((F.calibratedAxis j).Q (Reflect.change s j x))) = 0
    rw [F.calibrated_off i j ne,map_zero]
  · rw [agree,agree,agree,F.permute 0 1 2 (by decide) (by decide) (by decide)]
    exact hs.mono (by omega)
  · intro i j ne
    have a := (Near.refl (F.P i)).add (core ne)
    rw [Window.D,add_sub_cancel] at a
    rw [agree]
    exact a.mono (by omega)
  · intro i j ne
    obtain ⟨_,ik,jk⟩ := third (Ne.symm ne)
    rw [agree]
    exact ((F.getC (Ne.symm ne) ik jk).trans
      ((Near.refl (F.P i)).sub (core (Ne.symm ne)))).mono (by omega)

end AxisRepair

theorem chart [FiniteDimensional K V] [FiniteDimensional K W] (F : RawFrame K V W)
    (hd : finrank K W = 3 * finrank K V + d) : Nonempty (Chart F (10000*d)) := by
  have t : (F.v (p 0)).triple (F.v (p 1)) (F.v (p 2)) :=
    ⟨⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩,
      ⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩,F.pp _ _ (by decide),F.pp _ _ (by decide)⟩
  obtain ⟨b,r⟩ := triple_id_rank t
  have h := rk_complement b
  rw [r,hd] at h
  have gap : Near 1 (baseSum F) d := (Nat.add_left_cancel h).le
  let G : Window K V W d :=
    ⟨F,baseSum F,b,gap.bound,by intro l; rw [sub_self,zero_mul,mul_zero]; exact ⟨rfl,rfl⟩⟩
  exact AxisRepair.chart G gap.symm

end
end RankGap.Ternary.Stable
