import Arithmetic.Readers.StorageEntropy
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.FieldTheory.Finiteness

/-!
A certificate is a partial memory image. Distinct requested answers must
have disjoint sets of completions. This condition covers deterministic
adaptive readers and does not require a chosen ordering of their probes.
-/
noncomputable section
open scoped Classical
open Real Module
namespace ExactStorage

variable {C Q I V K : Type*}

def Fits (t : C → Option Q) (z : C → Q) : Prop :=
  ∀ c a, t c = some a → z c = a

def Realizes (s : V → C → Q) (T : V → C → Option Q) : Prop :=
  ∀ x, Fits (T x) (s x)

variable [Field K] [AddCommGroup V] [Module K V]

def Separates (L : Submodule K V) (T : V → C → Option Q) : Prop :=
  ∀ x y z, Fits (T x) z → Fits (T y) z → x-y ∈ L

variable [Fintype C] [Fintype Q]

def reads (t : C → Option Q) : Finset C :=
  Finset.univ.filter (fun c => t c ≠ none)

def Budget (n : ℕ) (T : V → C → Option Q) : Prop :=
  ∀ x, (reads (T x)).card ≤ n

def productMass (p : C → Q → ℝ) (z : C → Q) : ℝ :=
  ∏ c, p c (z c)

def projectMass (p : Q → ℝ) : Option Q → ℝ
  | none => 1
  | some a => p a

def cylinder (p : C → Q → ℝ) (t : C → Option Q) : ℝ :=
  ∏ c, projectMass (p c) (t c)

def ok (i : Option Q) (a : Q) : Prop := ∀ b, i = some b → a = b

omit [Fintype C] in
lemma project_eq {p : Q → ℝ} (hp : mass p = 1) (i : Option Q) :
    projectMass p i = ∑ a, if ok i a then p a else 0 := by
  cases i with
  | none =>
    have h (a : Q) : ok none a := fun b t => nomatch t
    simp only [projectMass,h,if_true]
    exact hp.symm
  | some b =>
    have h (a) : ok (some b) a ↔ a = b :=
      ⟨fun f => f b rfl, fun e c hc => e.trans (Option.some.inj hc)⟩
    simp [h,projectMass]

lemma product_total {p : C → Q → ℝ} (hp : ∀ c, mass (p c) = 1) :
    (∑ z, productMass p z) = 1 := by
  unfold productMass
  rw [← Fintype.prod_sum p]
  exact (Finset.prod_eq_one (fun c _ => hp c))

lemma cylinder_eq {p : C → Q → ℝ} (hp : ∀ c, mass (p c) = 1) (t : C → Option Q) :
    cylinder p t = ∑ z, if Fits t z then productMass p z else 0 := by
  let g := fun c a => if ok (t c) a then p c a else 0
  have u : cylinder p t = ∏ c, ∑ a, g c a :=
    Finset.prod_congr rfl fun c _ => project_eq (hp c) (t c)
  rw [u,Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : Fits t z
  · rw [if_pos h]
    exact Finset.prod_congr rfl fun c _ => if_pos (show ok (t c) (z c) from h c)
  · rw [if_neg h]
    change ¬ ∀ c, ok (t c) (z c) at h
    obtain ⟨c,hc⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ c) (if_neg hc)

variable [Fintype I]

/-- Inputs from an arbitrary injectively parametrized list. -/
def matched (e : I → V) (T : V → C → Option Q) (z : C → Q) : Finset I :=
  Finset.univ.filter fun i => Fits (T (e i)) z

omit [Fintype C] [Fintype Q] [AddCommGroup V] in
@[simp] lemma mem_matched {e : I → V} {T : V → C → Option Q} {z : C → Q} {i : I} :
    i ∈ matched e T z ↔ Fits (T (e i)) z := by simp [matched]

omit [AddCommGroup V] in
lemma cylinder_sum {p : C → Q → ℝ} (hp : ∀ c, mass (p c) = 1)
    (e : I → V) (T : V → C → Option Q) :
    (∑ i, cylinder p (T (e i))) =
      ∑ z, ((matched e T z).card : ℝ) * productMass p z := by
  simp only [cylinder_eq hp]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

variable [Fintype V]
variable {L : Submodule K V} {T : V → C → Option Q}

omit [Fintype C] [Fintype Q] in
lemma matched_le (h : Separates L T) {e : I → V} (he : Function.Injective e) (z : C → Q) :
    (matched e T z).card ≤ Fintype.card L := by
  by_cases ht : (matched e T z).Nonempty
  · obtain ⟨i,hi⟩ := ht
    let g : (matched e T z) → L := fun j =>
      ⟨e j - e i,h _ _ z (mem_matched.mp j.property) (mem_matched.mp hi)⟩
    have hg : Function.Injective g := by
      intro x y hxy
      have p : e x - e i = e y - e i := congrArg Subtype.val hxy
      exact Subtype.ext (he (sub_left_inj.mp p))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg
  · simp [Finset.not_nonempty_iff_eq_empty.mp ht]

/-- Kraft inequality with each distinct requested answer counted at most
as many times as the size of its kernel. -/
lemma kraft (h : Separates L T) {p : C → Q → ℝ}
    (hp : ∀ c, mass (p c) = 1) (hn : ∀ c a, 0 ≤ p c a)
    {e : I → V} (he : Function.Injective e) :
    (∑ i, cylinder p (T (e i))) ≤ Fintype.card L := by
  rw [cylinder_sum hp]
  calc
    _ ≤ ∑ z, (Fintype.card L : ℝ) * productMass p z := by
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast matched_le h he z)
        (Finset.prod_nonneg (fun c _ => hn c (z c)))
    _ = _ := by rw [← Finset.mul_sum, product_total hp, mul_one]

omit [Fintype V] [Fintype I] in
lemma uniform_cylinder (t : C → Option Q) :
    cylinder (fun _ _ => (Fintype.card Q : ℝ)⁻¹) t =
      ((Fintype.card Q : ℝ)⁻¹) ^ (reads t).card := by
  rw [← Finset.prod_const]
  unfold reads
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  cases t i <;> simp [projectMass]

end ExactStorage
end
