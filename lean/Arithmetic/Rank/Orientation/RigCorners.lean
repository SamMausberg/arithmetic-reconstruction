import Arithmetic.Rank.Orientation.RigInterface

/-! Transfer forbidden products to four corner equations in the calibrated axes. -/

namespace RankGap.Transfer.Oriented

open Module

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [FiniteDimensional K V]
  {F : SlotFit I K V W} {d : ℕ} (O : Oriented F d)

theorem compress_zero {a x : Vertex K V W} (b : End K W) (e : ℕ)
    (close : Near a.P b e) (h : a.apart x) (c : Vertex K V W) :
    rk (c.L ∘ₗ b ∘ₗ x.Q) ≤ e ∧ rk (x.L ∘ₗ b ∘ₗ c.Q) ≤ e := by
  have killed : a.P ∘ₗ x.Q = 0 := by
    apply LinearMap.ext
    intro v
    change a.Q (a.L (x.Q v)) = 0
    rw [h.1, map_zero]
  have kills : x.L ∘ₗ a.P = 0 := by
    apply LinearMap.ext
    intro v
    exact h.2 _
  constructor
  · have t := ((close.symm.pre x.Q).post c.L).bound
    rw [killed, LinearMap.comp_zero, sub_zero] at t
    exact t
  · have t := ((close.symm.post x.L).pre c.Q).bound
    rw [kills, LinearMap.zero_comp, sub_zero] at t
    exact t

theorem Rlink {i j : I} (ij : i ≠ j) {x : Vertex K V W}
    (h : (F.R (some i) (some j)).apart x) :
    rk (O.Q i x + O.p * O.Q j x) ≤ orientationCost*d ∧
    rk (O.q * O.Q i x) ≤ orientationCost*d ∧
    rk (O.P i x + O.P j x * O.q) ≤ orientationCost*d ∧
    rk (O.P i x * O.p) ≤ orientationCost*d := by
  have a := compress_zero _ _ (O.Rnear i j ij) h (O.axis (some i))
  have b := compress_zero _ _ (O.Rnear i j ij) h (O.axis (some j))
  have o := O.off (some i) (some j) (by simp [ij])
  have r := O.off (some j) (some i) (by simp [Ne.symm ij])
  let R := modelR O.axis O.p i j
  have e₁ : (O.axis (some i)).L ∘ₗ R ∘ₗ x.Q = O.Q i x + O.p * O.Q j x := by
    apply LinearMap.ext
    intro v
    simp [R,modelR,Q,Vertex.P,Vertex.diag,o _]
  have e₂ : (O.axis (some j)).L ∘ₗ R ∘ₗ x.Q = O.q * O.Q i x := by
    apply LinearMap.ext
    intro v
    simp [R,modelR,Q,q,Vertex.P,Vertex.diag,r _]
  have e₃ : x.L ∘ₗ R ∘ₗ (O.axis (some i)).Q = O.P i x + O.P j x * O.q := by
    apply LinearMap.ext
    intro v
    simp [R,modelR,P,q,Vertex.P,Vertex.diag,r _]
  have e₄ : x.L ∘ₗ R ∘ₗ (O.axis (some j)).Q = O.P i x * O.p := by
    apply LinearMap.ext
    intro v
    simp [R,modelR,P,Vertex.P,Vertex.diag,o _]
  rw [← e₁, ← e₂, ← e₃, ← e₄]
  exact ⟨a.1,b.1,a.2,b.2⟩

theorem Clink {i j : I} (ij : i ≠ j) {x : Vertex K V W}
    (h : (F.C (some i) (some j)).apart x) :
    rk (O.Q i x - O.q * O.Q j x) ≤ orientationCost*d ∧
    rk (O.p * O.Q i x) ≤ orientationCost*d ∧
    rk (O.P i x - O.P j x * O.p) ≤ orientationCost*d ∧
    rk (O.P i x * O.q) ≤ orientationCost*d := by
  have a := compress_zero _ _ (O.Cnear i j ij) h (O.axis (some i))
  have b := compress_zero _ _ (O.Cnear i j ij) h (O.axis (some j))
  have o := O.off (some i) (some j) (by simp [ij])
  have r := O.off (some j) (some i) (by simp [Ne.symm ij])
  let C := modelC O.axis O.p i j
  have e₁ : (O.axis (some i)).L ∘ₗ C ∘ₗ x.Q = O.Q i x - O.q * O.Q j x := by
    apply LinearMap.ext
    intro v
    simp [C,modelC,Q,q,Vertex.P,Vertex.diag,o _]
  have e₂ : (O.axis (some j)).L ∘ₗ C ∘ₗ x.Q = -(O.p * O.Q i x) := by
    apply LinearMap.ext
    intro v
    simp [C,modelC,Q,Vertex.P,Vertex.diag,r _]
  have e₃ : x.L ∘ₗ C ∘ₗ (O.axis (some i)).Q = O.P i x - O.P j x * O.p := by
    apply LinearMap.ext
    intro v
    simp [C,modelC,P,Vertex.P,Vertex.diag,r _]
  have e₄ : x.L ∘ₗ C ∘ₗ (O.axis (some j)).Q = -(O.P i x * O.q) := by
    apply LinearMap.ext
    intro v
    simp [C,modelC,P,q,Vertex.P,Vertex.diag,o _]
  rw [← e₁, ← rk_neg (O.p * O.Q i x), ← e₂, ← e₃, ← rk_neg (O.P i x * O.q), ← e₄]
  exact ⟨a.1,b.1,a.2,b.2⟩

end RankGap.Transfer.Oriented
