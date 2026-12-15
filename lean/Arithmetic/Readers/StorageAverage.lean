import Arithmetic.Readers.StorageEntropy
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Uniform conditional expectations onto cosets of submodules. We work
on kernels, so a common observation of two readers is indexed by the
sum of their kernels. No measure-theory conventions are needed.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V D E : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L M G : Submodule K V}

/-- Data on cosets of L. -/
def Fixed (L : Submodule K V) (f : V → D) : Prop :=
  ∀ x y, x - y ∈ L → f x = f y

lemma Fixed.shift {f : V → D} (h : Fixed L f) (x : V) {t : V} (ht : t ∈ L) :
    f (x + t) = f x := h _ _ (by simpa using ht)

lemma Fixed.mono {f : V → D} (h : Fixed L f) (hM : M ≤ L) : Fixed M f :=
  fun x y hxy => h x y (hM hxy)

lemma Fixed.comp {f : V → D} (h : Fixed L f) (g : D → E) :
    Fixed L (fun x => g (f x)) := fun x y hxy => congrArg g (h x y hxy)

lemma Fixed.mul {f g : V → ℝ} (h : Fixed L f) (j : Fixed L g) :
    Fixed L (fun x => f x * g x) := fun x y hxy => congrArg₂ (· * ·) (h x y hxy) (j x y hxy)

lemma Fixed.sup {f : V → D} (hl : Fixed L f) (hm : Fixed M f) :
    Fixed (L ⊔ M) f := by
  intro x y h
  obtain ⟨a,ha,b,hb,p⟩ := Submodule.mem_sup.mp h
  calc
    f x = f (y+b+a) := by congr 1; rw [add_assoc,add_comm b, p]; abel
    _ = f (y+b) := hl.shift _ ha
    _ = f y := hm.shift _ hb

variable [Fintype V]

/-- Average over all inputs having the same observation as x. -/
def av (L : Submodule K V) (f : V → ℝ) (x : V) : ℝ :=
  (Fintype.card L : ℝ)⁻¹ * ∑ t : L, f (x + t)

lemma card_pos (L : Submodule K V) : 0 < (Fintype.card L : ℝ) := by
  exact_mod_cast (Fintype.card_pos (α := L))

lemma av_congr {f g : V → ℝ} (x : V) (h : ∀ y, y - x ∈ L → f y = g y) :
    av L f x = av L g x := by
  unfold av
  congr 1
  exact Finset.sum_congr rfl fun t _ => h _ (by simp)

lemma av_mono {f g : V → ℝ} (h : ∀ x, f x ≤ g x) (L : Submodule K V) (x : V) :
    av L f x ≤ av L g x :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (inv_nonneg.mpr (card_pos L).le)

lemma av_nonneg {f : V → ℝ} (h : ∀ x, 0 ≤ f x) (L : Submodule K V) (x : V) :
    0 ≤ av L f x :=
  mul_nonneg (inv_nonneg.mpr (card_pos L).le) (Finset.sum_nonneg fun _ _ => h _)

@[simp] lemma av_const (L : Submodule K V) (r : ℝ) (x : V) :
    av L (fun _ => r) x = r := by
  simp only [av, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (card_pos L).ne' _

lemma av_add (L : Submodule K V) (f g : V → ℝ) (x : V) :
    av L (fun y => f y + g y) x = av L f x + av L g x := by
  simp only [av, Finset.sum_add_distrib,mul_add]

lemma av_sub (L : Submodule K V) (f g : V → ℝ) (x : V) :
    av L (fun y => f y - g y) x = av L f x - av L g x := by
  simp only [av, Finset.sum_sub_distrib,mul_sub]

lemma av_mul (L : Submodule K V) (r : ℝ) (f : V → ℝ) (x : V) :
    av L (fun y => r * f y) x = r * av L f x := by
  simp only [av, ← Finset.mul_sum]
  ring

lemma av_mul' (L : Submodule K V) (f : V → ℝ) (r : ℝ) (x : V) :
    av L (fun y => f y * r) x = av L f x * r := by
  simp only [av, ← Finset.sum_mul, mul_assoc]

lemma av_sum {I : Type*} [Fintype I] (L : Submodule K V) (f : I → V → ℝ) (x : V) :
    av L (fun y => ∑ i, f i y) x = ∑ i, av L (f i) x := by
  simp only [av, ← Finset.mul_sum]
  rw [Finset.sum_comm]

lemma Fixed.av_eq {f : V → ℝ} (h : Fixed L f) : av L f = f := by
  funext x
  rw [av_congr (g := fun _ => f x) x (fun y hy => h y x hy), av_const]

lemma Fixed.av_mul {f : V → ℝ} (h : Fixed L f) (g : V → ℝ) (x : V) :
    av L (fun y => f y * g y) x = f x * av L g x := by
  rw [av_congr (g := fun y => f x * g y) x (fun y hy => by rw [h y x hy]), ExactStorage.av_mul]

lemma Fixed.mul_av {f : V → ℝ} (h : Fixed L f) (g : V → ℝ) (x : V) :
    av L (fun y => g y * f y) x = av L g x * f x := by
  rw [av_congr (g := fun y => g y * f x) x (fun y hy => by rw [h y x hy]), av_mul']

lemma av_fixed (L : Submodule K V) (f : V → ℝ) : Fixed L (av L f) := by
  intro x y h
  unfold av
  congr 1
  let u : L := ⟨x-y,h⟩
  refine Fintype.sum_equiv (Equiv.addLeft u) _ _ ?_
  intro t
  simp only [Equiv.coe_addLeft,Submodule.coe_add,u]
  congr 1
  abel

lemma av_comm (L M : Submodule K V) (f : V → ℝ) :
    av L (av M f) = av M (av L f) := by
  funext x
  simp only [av, ← Finset.mul_sum]
  rw [mul_left_comm, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun t _ => by rw [add_right_comm]

lemma av_of_le (h : L ≤ M) (f : V → ℝ) : av L (av M f) = av M f :=
  ((av_fixed M f).mono h).av_eq

lemma av_absorb (h : L ≤ M) (f : V → ℝ) : av M (av L f) = av M f := by
  rw [av_comm, av_of_le h]

lemma av_sup (L M : Submodule K V) (f : V → ℝ) :
    av L (av M f) = av (L ⊔ M) f := by
  have P : Fixed M (av L (av M f)) := by
    rw [av_comm]
    exact av_fixed _ _
  have t := ((av_fixed L (av M f)).sup P).av_eq
  rw [av_absorb le_sup_left, av_absorb le_sup_right] at t
  exact t.symm

lemma Fixed.av_sup {f : V → ℝ} (h : Fixed L f) (M : Submodule K V) :
    av (L ⊔ M) f = av M f := by
  rw [sup_comm, ← ExactStorage.av_sup, h.av_eq]

lemma Fixed.av_sup' {f : V → ℝ} (h : Fixed L f) (M : Submodule K V) :
    av (M ⊔ L) f = av M f := by rw [sup_comm, h.av_sup]

/-- Conditional independence of the two observations over their common data. -/
lemma av_indep {f g : V → ℝ} (hf : Fixed L f) (hg : Fixed M g)
    (h : L ⊔ M = G) (x : V) :
    av G (fun y => f y * g y) x = av G f x * av G g x := by
  subst G
  rw [← av_sup, hf.av_sup M, hg.av_sup' L]
  have aux : av M (fun y => f y * g y) = fun y => av M f y * g y :=
    funext (hg.mul_av f)
  have fix : Fixed L (av M f) := by
    rw [← hf.av_sup M]
    exact (av_fixed _ _).mono le_sup_left
  rw [aux, fix.av_mul]

/-- Conditional entropy is concave in the vector of unnormalized masses. -/
lemma av_ent_le {A : Type*} [Fintype A] (L : Submodule K V)
    {f : A → V → ℝ} (hf : ∀ a x, 0 ≤ f a x) (x : V) :
    av L (fun y => ent (fun a => f a y)) x ≤ ent (fun a => av L (f a) x) := by
  unfold av
  rw [ent_mul]
  exact mul_le_mul_of_nonneg_left
    (ent_sum_le (f := fun (t : L) a => f a (x+t)) (fun t a => hf a _))
    (inv_nonneg.mpr (card_pos L).le)

end ExactStorage
end
