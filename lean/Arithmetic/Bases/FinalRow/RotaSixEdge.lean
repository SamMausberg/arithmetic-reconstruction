import Arithmetic.Bases.FinalRow.RotaSixDecode

/-! The result of the certificate is an equality on adjacent
oriented edges. Coordinate permutations propagate it to all edges. -/
open Matrix
noncomputable section
namespace Rota.Six
open Bits

lemma fresh (i j k : I) : ∃ l : I, l ≠ i ∧ l ≠ j ∧ l ≠ k := by
  revert i j k
  decide +kernel

lemma extend_triple (i j k : I) (h : i ≠ j) (g : j ≠ k) (f : i ≠ k) :
    ∃ e : Perm, e 0 = i ∧ e 1 = j ∧ e 2 = k := by
  let p := Equiv.swap 0 i
  have hi : p 0 = i := Equiv.swap_apply_left _ _
  have hn : p 1 ≠ i := hi ▸ p.injective.ne (by decide : (1 : I) ≠ 0)
  let q := p.trans (Equiv.swap (p 1) j)
  have h₀ : q 0 = i := by simp [q,hi,Equiv.swap_apply_of_ne_of_ne hn.symm h]
  have h₁ : q 1 = j := Equiv.swap_apply_left _ _
  have hm : q 2 ≠ i := h₀ ▸ q.injective.ne (by decide : (2 : I) ≠ 0)
  have hu : q 2 ≠ j := h₁ ▸ q.injective.ne (by decide : (2 : I) ≠ 1)
  refine ⟨q.trans (Equiv.swap (q 2) k),?_,?_,Equiv.swap_apply_left _ _⟩
  · simp [h₀,Equiv.swap_apply_of_ne_of_ne hm.symm f]
  simp [h₁,Equiv.swap_apply_of_ne_of_ne hu.symm g]

variable {K : Type*} [Field K]

def delta (X : Mat K) (i j : I) := (quad X id (moved i j)).det
def ratio (X : Mat K) (i j : I) := delta X i j / X.det^2
def energy (X B : Mat K) (i j : I) := B i i + ratio X i j * B i j

lemma delta_rows (h2 : (2 : K) = 0) (X : Mat K) (r : Perm) (i j : I) :
    delta (rows r X) i j = delta X (r i) (r j) := by
  have hh : quad (rows r X) id (moved i j) =
      (quad X id (moved (r i) (r j))).submatrix r id := by
    ext k l
    by_cases he : k = i
    · subst k; simp [quad,rows,moved]
    simp [quad,rows,moved,he,r.injective.ne he]
  rw [delta,delta,hh,det_permute,unit_one h2,one_mul]

lemma rep_goal (h2 : (2 : K) = 0) (X B : Mat K) (i j : I) :
    Represents (interpret X B) (goal i j) (X.det^2 * B i i + delta X i j * B i j) := by
  have ha := rep_point h2 X B id (id,i,i)
  have hb := rep_point h2 X B (moved i j) (id,i,j)
  simp only [quadratic,square_det h2] at ha hb
  exact ha.add hb h2

def Verdict (K : Type*) [Field K] : Prop :=
  ∀ (X B : Mat K), AllCore X B → Represents (interpret X B) target 0

lemma chain (h2 : (2 : K) = 0) (hv : Verdict K) (hp : target.isSome)
    {X B : Mat K} (hx : X.det ≠ 0) (h : AllCore X B)
    (i j k : I) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    energy X B i j = energy X B j k := by
  obtain ⟨e, rfl, rfl, rfl⟩ := extend_triple i j k hij hjk hik
  have hh : AllCore (rows e X) (both e B) := fun r => h (r.trans e)
  have hr := (rep_goal h2 (rows e X) (both e B) 0 1).add
    (rep_goal h2 (rows e X) (both e B) 1 2) h2
  have he := hr.unique (hv _ _ hh) rfl hp
  have hm : (rows e X).det = X.det := by rw [rows,det_permute,unit_one h2,one_mul]
  rw [hm,delta_rows h2,delta_rows h2] at he
  simp only [both,submatrix_apply] at he
  have hn : X.det ^ 2 ≠ 0 := pow_ne_zero _ hx
  have norm (a b : I) :
      energy X B a b * (X.det ^ 2) = X.det ^ 2 * B a a + delta X a b * B a b := by
    unfold energy ratio
    rw [add_mul, mul_right_comm _ (B a b),div_mul_cancel₀ _ hn,mul_comm (B a a)]
  apply mul_right_cancel₀ hn
  rw [norm,norm]
  exact (eq_neg_of_add_eq_zero_left he).trans
    (neg_eq_of_add_eq_zero_left (by rw [← two_mul,h2,zero_mul]))

omit [Field K] in
lemma edge_constant {f : I → I → K}
    (h : ∀ i j k, i ≠ j → j ≠ k → i ≠ k → f i j = f j k) :
    ∀ i j, i ≠ j → f i j = f 0 1 := by
  have ho (i j k : I) (hij : i ≠ j) (hik : i ≠ k) : f i j = f i k := by
    obtain ⟨u,hu,hj,hk⟩ := fresh i j k
    exact (h u i j hu hij hj).symm.trans (h u i k hu hik hk)
  intro i j hij
  by_cases he : i = 0
  · subst i; exact ho 0 j 1 hij (by decide)
  obtain ⟨u,hu,hu',_⟩ := fresh i 0 0
  exact (ho i j 0 hij he).trans ((h i 0 u he hu'.symm hu.symm).trans
    (ho 0 u 1 hu'.symm (by decide)))

end Rota.Six
