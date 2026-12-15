import Arithmetic.Readers.StorageRules
import Arithmetic.Readers.StorageMean
import Arithmetic.Readers.StorageKernels
import Arithmetic.Readers.StorageCost

/-!
The second test can be chosen after seeing the one additional triple.
The two allowed choices may have different conditional costs. Keeping the
minimum inside the average is essential to match the four-reader bound.
-/
noncomputable section
open scoped Classical
open Real
namespace ExactStorage

variable {K V Q : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
variable {A B C D : Submodule K V} {X Y Z : V → Rule Q}

def cost (H : Submodule K V) (X : V → Rule Q) := av H (fun x => fee (X x))

lemma cost_cross (C D : Submodule K V) (h : Fixed (A ⊔ B) X) :
    cost (deep A B C D) X = cost (cross A B C D) X := by
  unfold cost
  rw [←deep_join_pair, (h.comp fee).av_sup]

lemma cost_fixed (C D : Submodule K V) (h : Fixed (A ⊔ B) X) :
    Fixed (near A B C D) (cost (deep A B C D) X) := by
  rw [cost_cross C D h]
  exact (av_fixed _ _).mono (near_le_cross _ _ _ _)

def firstWins (H : Submodule K V) (Y Z : V → Rule Q) (x : V) : Prop :=
  cost H Y x ≤ cost H Z x

def cheaper (H : Submodule K V) (Y Z : V → Rule Q) (x : V) :=
  if firstWins H Y Z x then Y x else Z x

lemma choice_fixed (B : Submodule K V) (hy : Fixed (A ⊔ C) Y) (hz : Fixed (A ⊔ D) Z) :
    Fixed (near A B C D) (firstWins (deep A B C D) Y Z) := by
  have u := cost_fixed B D hy
  have v := cost_fixed B C hz
  rw [←deep23, ←near23] at u
  rw [←deep23, ←near23, ←deep34, ←near34] at v
  intro x y h
  unfold firstWins
  rw [u x y h, v x y h]

lemma cheaper_fixed (B : Submodule K V) (hy : Fixed (A ⊔ C) Y) (hz : Fixed (A ⊔ D) Z) :
    Fixed (pool A B C D) (cheaper (deep A B C D) Y Z) := by
  have u := (choice_fixed B hy hz).mono (pool_le_near _ _ _ _)
  have v : pool A B C D ≤ A ⊔ C := inf_le_left.trans inf_le_right
  have t : pool A B C D ≤ A ⊔ D := inf_le_right
  intro x y h
  unfold cheaper
  simp only [u x y h, hy x y (v h), hz x y (t h)]

lemma cost_cheaper (H : Submodule K V) (Y Z : V → Rule Q) :
    cost H (cheaper H Y Z) = fun x => min (cost H Y x) (cost H Z x) := by
  have h : Fixed H (firstWins H Y Z) := by
    intro x y hxy
    unfold firstWins cost
    rw [av_fixed H (fun x => fee (Y x)) x y hxy, av_fixed H (fun x => fee (Z x)) x y hxy]
  funext x
  by_cases p : firstWins H Y Z x
  · rw [min_eq_left p]
    apply av_congr
    intro y hy
    simp only [cheaper,h y x hy,if_pos p]
  · rw [min_eq_right (le_of_not_ge p)]
    apply av_congr
    intro y hy
    simp only [cheaper,h y x hy,if_neg p]

lemma respects_cheaper {w : Q → V → ℝ} (H : Submodule K V) (hy : Respects w Y)
    (hz : Respects w Z) : Respects w (cheaper H Y Z) := by
  intro x a h
  unfold cheaper
  split
  · exact hy x a h
  · exact hz x a h

lemma independent_cheaper (hx : Fixed (A ⊔ B) X) (hy : Fixed (A ⊔ C) Y)
    (hz : Fixed (A ⊔ D) Z) :
    IndependentRules (cross A B C D) X (cheaper (deep A B C D) Y Z) := by
  let H := deep A B C D
  let S := firstWins H Y Z
  have hs : Fixed (near A B C D) S := choice_fixed B hy hz
  have hy' := hy.mono (branch_le_pair A B C D)
  have hz' := hz.mono (branch_le_pair A B D C)
  have hsy := hs.mono (branch_le_near A B C D)
  rw [near34] at hs
  have hsz := hs.mono (branch_le_near A B D C)
  intro i j x
  let f := fun y => mark i (X y)
  let g := fun y => if S y then mark j (Y y) else 0
  let k := fun y => if S y then 0 else mark j (Z y)
  have fg : Fixed (branch A B C D) g := by
    intro y z h
    simp only [g,hsy y z h,hy' y z h]
  have fk : Fixed (branch A B D C) k := by
    intro y z h
    simp only [k,hsz y z h,hz' y z h]
  have u := av_indep (hx.comp (mark i)) fg (branch_join_pair A B C D) x
  have v := av_indep (hx.comp (mark i)) fk
    ((branch_join_pair A B D C).trans (cross_tail A B D C)) x
  have join (y : V) : mark j (cheaper (deep A B C D) Y Z y) = g y + k y := by
    simp only [cheaper,g,k,S,H]
    split <;> simp
  simp only [ruleMass, join, mul_add, av_add]
  linarith only [u,v]

/-- Multiply by the expected first cost before averaging the second cost.
Both the first cost and the minimizing choice are fixed on H. -/
lemma pair_charge (hx : Fixed (A ⊔ B) X) (Y Z : V → Rule Q)
    (C D : Submodule K V) :
    mean (fun x => cost (cross A B C D) X x *
        cost (cross A B C D) (cheaper (deep A B C D) Y Z) x) =
    mean (fun x => cost (deep A B C D) X x *
        min (cost (deep A B C D) Y x) (cost (deep A B C D) Z x)) := by
  let G := cross A B C D
  let H := deep A B C D
  let F := fun x => fee (cheaper H Y Z x)
  have h : H ≤ G := deep_le_cross _ _ _ _
  have a : Fixed G (cost H X) := by
    dsimp only [H,G]
    rw [cost_cross C D hx]
    exact av_fixed _ _
  have b : (fun x => min (cost H Y x) (cost H Z x)) = av H F := (cost_cheaper H Y Z).symm
  have p : (fun x => cost H X x * av G F x) =
      av G (fun x => cost H X x * av H F x) := by
    funext x
    rw [a.av_mul, av_absorb h]
  rw [← cost_cross C D hx]
  change mean (fun x => cost H X x * av G F x) = mean _
  rw [p, mean_av, ← b]

variable [Fintype Q]

/-- The left side of the per-ordered-pair charge in nats. -/
def charge (A B C D : Submodule K V) (w : Q → V → ℝ) :=
  mean (fun x => ∑ a, w a x) * log (Fintype.card Q) +
    mean (hcond (cross A B C D) w) + 2 * mean (hcond (pool A B C D) w)

theorem dynamic_cost {w : Q → V → ℝ}
    (hq : 2 ≤ Fintype.card Q) (hw : ∀ a x, 0 ≤ w a x) (hu : ∀ x, (∑ a, w a x) ≤ 1)
    (hx : Fixed (A ⊔ B) X) (hy : Fixed (A ⊔ C) Y) (hz : Fixed (A ⊔ D) Z)
    (rx : Respects w X) (ry : Respects w Y) (rz : Respects w Z) :
    charge A B C D w ≤
      mean (fun x => cost (deep A B C D) X x *
        min (cost (deep A B C D) Y x) (cost (deep A B C D) Z x)) * log (Fintype.card Q) := by
  have p := mean_mono (two_tests hq hw hu (pool_le_cross A B C D)
    rx (respects_cheaper (deep A B C D) ry rz) (hx.mono (pool_le_pair A B C D))
    (cheaper_fixed B hy hz) (independent_cheaper hx hy hz))
  simp only [mean_add,mean_mul,mean_mul',mean_av] at p
  rw [←pair_charge hx Y Z C D]
  exact p

end ExactStorage
end
