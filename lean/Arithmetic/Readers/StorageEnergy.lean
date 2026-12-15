import Arithmetic.Readers.StorageBessel

/-!
Energy accounting for a collection of letter-valued signals. Shared
incidences are charged at the two endpoints. All scalar weights in
this lemma are unnormalized and nonnegative.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {V R I K : Type*}

lemma means_numeric {m x y w a b c d : ℝ}
    (hw : 0 ≤ w) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hy : 0 ≤ y)
    (p : 2*x ≤ 3*w*a*b) (q : 2*y ≤ 3*w*c*d) (r : m^2 ≤ x*y) :
    4*m ≤ 3*w*a*d + 3*w*c*b := by
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (4*m)^2 ≤ 4*(2*x)*(2*y) := by linarith only [r]
    _ ≤ 4*(3*w*a*b)*(3*w*c*d) :=
      mul_le_mul (mul_le_mul_of_nonneg_left p (by norm_num)) q (by positivity) (by positivity)
    _ ≤ (3*w*a*d+3*w*c*b)^2 := by linarith only [sq_nonneg (3*w*a*d-3*w*c*b)]

variable [Fintype V] [Fintype R]

lemma meanInner_nonneg (F : R → V → ℝ) : 0 ≤ meanInner F F :=
  Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma meanInner_cs (F G : R → V → ℝ) :
    meanInner F G ^ 2 ≤ meanInner F F * meanInner G G := by
  simpa only [meanInner,pow_two] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => mean (F a)) (fun a => mean (G a))

variable [Field K] [AddCommGroup V] [Module K V]

def offer (L : I → Submodule K V) (F : I → R → V → ℝ)
    (edges : I → I → Prop) (i j : I) :=
  appliedPower (edges i j) (L i ⊔ L j) (F i)

def directedCost (L : I → Submodule K V) (F : I → R → V → ℝ)
    (edges : I → I → Prop) (w : ℝ) (p d : I → ℝ) (i j : I) :=
  3*w*p i*d j + 2*offer L F edges i j

structure SignalBounds (L : I → Submodule K V) (F : I → R → V → ℝ)
    (edges : I → I → Prop) (w : ℝ) (p d : I → ℝ) : Prop where
  width : 0 ≤ w
  probabilities : ∀ i, 0 ≤ p i
  losses : ∀ i, 0 ≤ d i
  fixed : ∀ i a, Fixed (L i) (F i a)
  diagonal : ∀ i, crossEnergy (F i) (F i) = w * p i
  separated : ∀ i j, i ≠ j → ¬edges i j → crossEnergy (F i) (F j) = 0
  symmetric : ∀ i j, edges i j → edges j i
  means : ∀ i, 2 * meanInner (F i) (F i) ≤ 3*w*p i*d i

namespace SignalBounds
variable {L : I → Submodule K V} {F : I → R → V → ℝ}
variable {edges : I → I → Prop} {w : ℝ} {p d : I → ℝ}

lemma cost_nonneg (b : SignalBounds L F edges w p d) (i j : I) :
    0 ≤ directedCost L F edges w p d i j :=
  add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) b.width)
    (b.probabilities i)) (b.losses j)) (mul_nonneg (by norm_num) (appliedPower_nonneg _ _ _))

lemma entry (b : SignalBounds L F edges w p d) (i j : I) :
    4 * crossEnergy (F i) (F j) ≤ (if i=j then 4*w*p i else 0) +
      directedCost L F edges w p d i j + directedCost L F edges w p d j i := by
  by_cases ne : i=j
  · subst j
    rw [if_pos rfl,b.diagonal]
    linarith only [b.cost_nonneg i i]
  rw [if_neg ne]
  by_cases on : edges i j
  · have e := shared_bound (b.fixed i) (b.fixed j)
    have c := means_numeric b.width (b.probabilities i) (b.losses i)
      (b.probabilities j) (b.losses j) (meanInner_nonneg _)
      (b.means i) (b.means j) (meanInner_cs _ _)
    simp only [directedCost,offer,appliedPower,if_pos on,if_pos (b.symmetric i j on)]
    linarith only [e,c]
  · rw [b.separated i j ne on]
    linarith only [b.cost_nonneg i j,b.cost_nonneg j i]

variable [Fintype I]

lemma cost_sum (L : I → Submodule K V) (F : I → R → V → ℝ)
    (edges : I → I → Prop) (w : ℝ) (p d : I → ℝ) :
    (∑ i, ∑ j, directedCost L F edges w p d i j) =
      3*w*(∑ i, p i)*(∑ j, d j) + 2 * ∑ i, ∑ j, offer L F edges i j := by
  simp only [directedCost,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]

lemma global (b : SignalBounds L F edges w p d) (G : I → Submodule K V)
    (contains : ∀ i j, edges i j → G i ≤ L i ⊔ L j)
    (pairs : ∀ i j k, edges i j → edges i k → j ≠ k → L i ⊔ L j ⊔ (L i ⊔ L k) = ⊤) :
    2 * (∑ i, ∑ j, crossEnergy (F i) (F j)) ≤
      2*w*(∑ i, p i) + 3*w*(∑ i, p i)*(∑ i, d i) + 2 * ∑ i, powerOn (G i) (F i) := by
  have r : (∑ i, ∑ j, offer L F edges i j) ≤ ∑ i, powerOn (G i) (F i) :=
    Finset.sum_le_sum (fun i _ => bessel_vector (edges i) (fun j => L i ⊔ L j)
      (G i) (contains i) (pairs i) (F i))
  have a := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    Finset.sum_le_sum (s:=Finset.univ) fun j _ => b.entry i j
  have sw : (∑ i, ∑ j, directedCost L F edges w p d j i) =
      ∑ i, ∑ j, directedCost L F edges w p d i j := Finset.sum_comm
  simp only [Finset.sum_add_distrib,Fintype.sum_ite_eq,←Finset.mul_sum,sw,cost_sum] at a
  linarith only [a,r]

end SignalBounds
end ExactStorage
end
