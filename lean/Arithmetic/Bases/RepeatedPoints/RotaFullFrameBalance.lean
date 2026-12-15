import Arithmetic.Bases.RepeatedPoints.RotaFullFrameTotal
import Arithmetic.Bases.Arrays.RotaEquitable

/-!
# Simultaneous palette balancing

The same number of points is given in every row. If no point occurs
more often than the width, the points can be properly coloured by the
columns. Among the proper colourings one can keep every specified palette
close to its average, with a logarithmic allowance in the total number
of tests.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι π : Type*} [Fintype ι] [Fintype γ] {T : ι → Set γ} {b : ℕ}

lemma exists_proper (hs : ∀ i, (T i).ncard = b) (hf : ∀ x, freq T x ≤ b) :
    ∃ Z : ι → Fin b → γ, Proper T Z := by
  let r := Sigma.fst (β := fun i ↦ ↥(T i))
  let u := fun _ : Labels T ↦ ()
  let m := fun _ : Unit ↦ Fintype.card ι
  have hr (i) : {x : Labels T | r x = i}.ncard = b :=
    (ncard_image_of_injOn (point_inj_row T i)).symm.trans
      ((congrArg ncard (row_image T i)).trans (hs i))
  have hu (v : Unit) : {x | u x = v}.ncard = b * m v := by
    have h : ∀ i, (Regular.part univ r i).ncard = b := by
      intro i
      simpa [Regular.part] using hr i
    rw [show {x | u x = v} = Set.univ by ext; simp,Regular.total h,Nat.mul_comm]
  have hc (v : Unit) (y : γ) :
      {x : Labels T | u x = v ∧ Rota.point x = y}.ncard ≤ b := by
    refine le_trans ?_ (hf y)
    refine ncard_le_ncard_of_injOn r ?_ ?_
    · intro x hx
      exact hx.2 ▸ x.2.property
    intro x hx z hz he
    exact (point_inj_row T (r z)) (x₁ := x) (x₂ := z) he rfl (hx.2.trans hz.2.symm)
  obtain ⟨f,hl,-,hc⟩ := equitable r u Rota.point b m hr hu hc
  have h (i : ι) (j : Fin b) : ∃ x, r x = i ∧ f x = j :=
    (hl i).surjOn (mem_univ j)
  choose x hx hfx using h
  refine ⟨fun i j ↦ Rota.point (x i j),?_,?_⟩
  · intro i
    constructor
    · intro j k h
      have e := (point_inj_row T i) (x₁ := x i j) (x₂ := x i k) (hx i j) (hx i k) h
      exact (hfx i j).symm.trans ((congrArg f e).trans (hfx i k))
    rw [← row_image T i]
    ext y
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨x i j,hx i j,rfl⟩
    rintro ⟨z,hz,rfl⟩
    have hz' := (hl i).injOn (x₁ := x i (f z)) (x₂ := z) (hx _ _) hz (hfx i _)
    exact ⟨f z,congrArg Rota.point hz'⟩
  intro j i k h
  have e := hc () (Rota.point (x k j)) (x₁ := x i j) (x₂ := x k j)
    ⟨rfl,h⟩ ⟨rfl,rfl⟩ ((hfx i j).trans (hfx k j).symm)
  exact (hx i j).symm.trans ((congrArg r e).trans (hx k j))

lemma mass_eq_sum (T : ι → Set γ) (Q : Set γ) :
    mass T Q = ∑ x ∈ Q.toFinset, freq T x := by
  have h (i) : (Q ∩ T i).ncard = ∑ x ∈ Q.toFinset, flag (T i) x :=
    (congrArg ncard (inter_comm _ _)).trans (flag_sum _ _).symm
  unfold mass
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [freq,ncard_eq_toFinset_card',toFinset_setOf]
  simp only [flag,Finset.sum_boole,Nat.cast_id]

theorem balance [Fintype π] (hs : ∀ i, (T i).ncard = b) (hf : ∀ x, freq T x ≤ b)
    (Q : π → Set γ) (m : π → ℕ) (hm : ∀ i, m i ≤ b)
    (ht : ∀ i, 2*mass T (Q i) + b ≤ b*m i)
    (hl : ∀ i, Fintype.card π * b^2 < 2^(m i)) :
    ∃ Z : ι → Fin b → γ, Proper T Z ∧
      ∀ i c, (Q i ∩ strip Z c).ncard < 2*m i := by
  obtain ⟨Y,hY⟩ := exists_proper hs hf
  obtain ⟨Z,hZ⟩ := exists_best Q m hY
  exact ⟨Z,hZ.toProper,hZ.small hm ht hl⟩

end Rota.Full.Balance
