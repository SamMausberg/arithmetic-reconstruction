import Arithmetic.Bases.Packing.RotaEnergyDef

/-!
# The change in the sum of squared codegrees

The change of the two incidence columns has rank one. Its effect on
the codegree matrix is a sum of two transposed rank-one matrices.
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {P Q : ι → Finset ι} {r : ℕ} {j l : ι} {A E X Y : Finset ι}

def delta (X Y : Finset ι) (x : ι) := bit X x - bit Y x

def rest (P : ι → Finset ι) (j l : ι) (X Y : Finset ι) (x : ι) :=
  bit (P j) x - bit (P l) x - delta X Y x

structure Changed (P Q : ι → Finset ι) (j l : ι) (X Y : Finset ι) : Prop where
  newJ : Q j = (P j \ X) ∪ Y
  newL : Q l = (P l \ Y) ∪ X
  same : ∀ k, k ≠ j → k ≠ l → Q k = P k
  left : X ⊆ P j \ P l
  right : Y ⊆ P l \ P j

omit [Fintype ι] in
lemma bit_move {S X Y : Finset ι} (h : X ⊆ S) (hd : Disjoint S Y) (x : ι) :
    bit ((S \ X) ∪ Y) x = bit S x - bit X x + bit Y x := by
  by_cases hx : x ∈ X
  · have hs := h hx
    have hy := disjoint_left.mp hd hs
    simp [bit,hx,hy,hs]
  by_cases hy : x ∈ Y
  · have hs := disjoint_right.mp hd hy
    simp [bit,hx,hy,hs]
  simp [bit,hx,hy]

lemma Changed.entry (h : Changed P Q j l X Y) (hne : j ≠ l) (x y : ι) :
    N Q x y = N P x y -
      (delta X Y x * rest P j l X Y y + delta X Y y * rest P j l X Y x) := by
  have hj (z : ι) : bit (Q j) z = bit (P j) z - bit X z + bit Y z := by
    rw [h.newJ]
    exact bit_move (h.left.trans sdiff_subset)
      (disjoint_left.mpr fun _ hs hy ↦ (mem_sdiff.mp (h.right hy)).2 hs) z
  have hl (z : ι) : bit (Q l) z = bit (P l) z - bit Y z + bit X z := by
    rw [h.newL]
    exact bit_move (h.right.trans sdiff_subset)
      (disjoint_left.mpr fun _ hs hx ↦ (mem_sdiff.mp (h.left hx)).2 hs) z
  let f (R : ι → Finset ι) (k : ι) := bit (R k) x * bit (R k) y
  have ht : (∑ k ∈ univ \ {j,l}, f Q k) = ∑ k ∈ univ \ {j,l}, f P k := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hu : k ≠ j ∧ k ≠ l := by simpa using hk
    unfold f
    rw [h.same _ hu.1 hu.2]
  change (∑ k, f Q k) = (∑ k, f P k) - _
  rw [← sum_sdiff (subset_univ {j,l}) (f := f Q),← sum_sdiff (subset_univ {j,l}) (f := f P),ht]
  simp only [sum_insert (show j ∉ ({l} : Finset ι) by simpa using hne),sum_singleton,
    f,hj,hl,rest,delta]
  ring

lemma sum_indicator (A : Finset ι) : ∑ x, bit A x = (#A : ℤ) := by
  simpa using sum_bit_sub univ A

lemma delta_bound (X Y : Finset ι) :
    (∑ x, delta X Y x ^ 2) ≤ (#X:ℤ) + #Y := by
  rw [← sum_indicator,← sum_indicator Y,← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  unfold delta bit
  split <;> split <;> decide

omit [Fintype ι] in
lemma Changed.rest_le (h : Changed P Q j l X Y) (x : ι) :
    rest P j l X Y x ≤ bit (P j) x ∧
    rest P j l X Y x ^ 2 ≤ bit (P j) x + bit (P l) x := by
  by_cases hx : x ∈ X
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp (h.left hx)
    have hy : x ∉ Y := fun hy ↦ hb (mem_sdiff.mp (h.right hy)).1
    simp [rest,delta,bit,hx,hy,ha,hb]
  by_cases hy : x ∈ Y
  · obtain ⟨ha,hb⟩ := mem_sdiff.mp (h.right hy)
    simp [rest,delta,bit,hx,hy,ha,hb]
  simp only [rest,delta,bit,if_neg hx,if_neg hy]
  split <;> split <;> decide

lemma Changed.rest_bound (h : Changed P Q j l X Y) (hb : Bounded P r) :
    (∑ x, rest P j l X Y x ^ 2) ≤ 2*(r:ℤ) := by
  refine (sum_le_sum (s := univ) fun x _ ↦ (h.rest_le x).2).trans ?_
  rw [sum_add_distrib,sum_indicator,sum_indicator]
  have := hb.col j
  have := hb.col l
  omega

def linear (P : ι → Finset ι) (d z : ι → ℤ) :=
  ∑ x, d x * ∑ y, N P x y * z y

omit [DecidableEq ι] in
lemma quadratic (N : ι → ι → ℤ) (hs : ∀ x y, N x y = N y x) (d z : ι → ℤ) :
    (∑ x, ∑ y, (N x y - (d x * z y + d y * z x)) ^ 2) +
      4 * (∑ x, d x * ∑ y, N x y * z y) ≤
    (∑ x, ∑ y, N x y ^ 2) + 4 * (∑ x, d x ^ 2) * (∑ y, z y ^ 2) := by
  have hl : (∑ x, ∑ y, d x * (N x y * z y)) = (∑ x, d x * ∑ y, N x y * z y) := by
    simp_rw [mul_sum]
  have hr : (∑ x, ∑ y, d y * (N x y * z x)) = (∑ x, d x * ∑ y, N x y * z y) := by
    rw [sum_comm,← hl]
    exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [hs y x]
  have hq : (∑ x, ∑ y, d x ^ 2 * z y ^ 2) = (∑ x, d x ^ 2) * (∑ y, z y ^ 2) := by
    simp_rw [sum_mul,mul_sum]
  have hq' : (∑ x, ∑ y, d y ^ 2 * z x ^ 2) = (∑ x, d x ^ 2) * (∑ y, z y ^ 2) :=
    sum_comm.trans hq
  have hh (x y : ι) :
      (N x y - (d x * z y + d y * z x)) ^ 2 +
        2*(d x * (N x y * z y)) + 2*(d y * (N x y * z x)) ≤
      N x y ^ 2 + 2*(d x ^ 2 * z y ^ 2) + 2*(d y ^ 2 * z x ^ 2) := by
    nlinarith only [sq_nonneg (d x*z y-d y*z x)]
  have hw := sum_le_sum (s := univ) fun x _ ↦ sum_le_sum (s := univ) (fun y _ ↦ hh x y)
  simp only [sum_add_distrib,← mul_sum _ _ (2 : ℤ),hl,hr,hq,hq'] at hw
  linarith only [hw]

lemma Choice.gain (h : Choice P r j l A E) (hb : Bounded P r)
    (s : Changed P Q j l X Y) (hx : X ⊆ A) (hy : Y ⊆ P l \ E) (hc : #Y ≤ #X) :
    3 * (#X:ℤ) * r^2 ≤ 100 * linear P (delta X Y) (rest P j l X Y) := by
  let z := rest P j l X Y
  let g (x : ι) := ∑ y, N P x y * z y
  have he (x : ι) : g x = u P x j - u P x l -
      ((∑ y ∈ X, N P x y) - ∑ y ∈ Y, N P x y) := by
    simp only [g,z,rest,delta,mul_sub,sum_sub_distrib,sum_bit,u]
  have hX (x : ι) (hm : x ∈ X) : 15*(r:ℤ)^2 ≤ 100*g x := by
    have ht : 100*(#X:ℤ)*r ≤ 13*(r:ℤ)*r := by
      exact_mod_cast Nat.mul_le_mul_right r
        ((Nat.mul_le_mul_left 100 (card_le_card hx)).trans h.small)
    rw [he]
    nlinarith only [ht,h.high x (hx hm),h.low x (hx hm),hb.sum_N_le x X,
      sum_nonneg (s := Y) (fun y _ ↦ N_nonneg P x y)]
  have hY (x : ι) (hm : x ∈ Y) : 100*g x ≤ 12*(r:ℤ)^2 := by
    apply le_trans _ (h.other x (hy hm))
    apply mul_le_mul_of_nonneg_left _ (by decide)
    rw [u,← sum_bit]
    exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (s.rest_le y).1 (N_nonneg _ _ _)
  have hlin : linear P (delta X Y) z = (∑ x ∈ X, g x) - ∑ x ∈ Y, g x := by
    change (∑ x, (bit X x - bit Y x) * g x) = _
    simp_rw [mul_comm _ (g _), mul_sub, sum_sub_distrib, sum_bit]
  have h₁ := sum_le_sum (s := X) hX
  have h₂ := sum_le_sum (s := Y) hY
  simp only [sum_const,nsmul_eq_mul,← mul_sum _ _ (100:ℤ)] at h₁ h₂
  change _ ≤ 100 * linear P (delta X Y) z
  rw [hlin]
  have h₃ := mul_le_mul_of_nonneg_right (show (#Y:ℤ) ≤ #X by exact_mod_cast hc)
    (sq_nonneg (r:ℤ))
  linarith only [h₁,h₂,h₃]

theorem Choice.drop (h : Choice P r j l A E) (hb : Bounded P r) (hr : 200 ≤ r)
    (s : Changed P Q j l X Y) (hx : X ⊆ A) (hy : Y ⊆ P l \ E)
    (hn : X.Nonempty) (hc : #Y ≤ #X) : value Q < value P := by
  let d := delta X Y
  let z := rest P j l X Y
  have hg := h.gain hb s hx hy hc
  have hm : 0 < (#X:ℤ) := by exact_mod_cast card_pos.mpr hn
  have hu : (∑ x, d x ^ 2) * (∑ y, z y ^ 2) ≤ (2*(#X:ℤ)) * (2*r) := by
    exact mul_le_mul ((delta_bound X Y).trans (by omega)) (s.rest_bound hb)
      (sum_nonneg fun _ _ ↦ sq_nonneg _) (by omega)
  have hh : value Q + 4 * linear P d z ≤
      value P + 4 * (∑ x, d x ^ 2) * (∑ y, z y ^ 2) := by
    unfold value linear
    simp_rw [s.entry h.ne]
    exact quadratic (N P) (N_symm P) d z
  have ht : 0 < (#X:ℤ)*r := mul_pos hm (by omega)
  have hs := mul_le_mul_of_nonneg_right (show (200:ℤ) ≤ r by omega) ht.le
  change 3 * (#X:ℤ) * r^2 ≤ 100 * linear P d z at hg
  nlinarith only [hh,hg,hu,ht,hs]

end Rota.Energy
