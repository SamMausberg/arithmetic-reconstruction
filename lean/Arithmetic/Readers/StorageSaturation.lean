import Arithmetic.Readers.StorageCylinder
import Arithmetic.Readers.StorageAverage

/-!
Saturated partial certificates. The only decoder assumption is disjointness
of cylinders at distinct answers. Saturation forces the full partial record
to depend only on the requested answer.
-/
noncomputable section
open scoped Classical
open Real Module
namespace ExactStorage

variable {C V K : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {L : Submodule K V} {T : V → C → Option K} {s : V → C → K}

/-- Dimension of the requested observation with kernel L. -/
def demand (L : Submodule K V) : ℕ := finrank K V - finrank K L

/-- An arbitrary-length private certificate reader. -/
structure Private (L : Submodule K V) (s : V → C → K) (T : V → C → Option K) : Prop where
  realizes : Realizes s T
  separates : Separates L T
  fixed : Fixed L T

variable [Fintype C]

/-- Any budget-saturating decoder is allowed here, including nonlinear
adaptive readers. Correctness says that any completion of the read cells
specifies at most one requested answer. -/
structure Reader (L : Submodule K V) (s : V → C → K) (T : V → C → Option K) : Prop where
  realizes : Realizes s T
  separates : Separates L T
  budget : Budget (demand L) T

variable [Fintype K] [Fintype V]

omit [Fintype C] in
lemma card_split (L : Submodule K V) :
    (Fintype.card V : ℝ) = (Fintype.card K : ℝ) ^ demand L * Fintype.card L := by
  rw [Module.card_eq_pow_finrank (K := K) (V := V),
    Module.card_eq_pow_finrank (K := K) (V := L), Nat.cast_pow, Nat.cast_pow, ←pow_add,
    demand, Nat.sub_add_cancel L.finrank_le]

lemma budget_lower (h : Budget (demand L) T) :
    (Fintype.card L : ℝ) ≤ ∑ x, cylinder (fun _ _ => (Fintype.card K : ℝ)⁻¹) (T x) := by
  have p : 1 ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have q : 0 < (Fintype.card K : ℝ) := zero_lt_one.trans_le p
  calc
    _ = ∑ _ : V, ((Fintype.card K : ℝ)⁻¹) ^ demand L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_split L, inv_pow]
      field_simp
    _ ≤ _ := by
      refine Finset.sum_le_sum ?_
      intro x _
      rw [uniform_cylinder]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ p) (h x)

/-- Each full memory image is compatible with exactly as many inputs as
there are points in one answer class. -/
lemma saturated_count (h : Separates L T) (b : Budget (demand L) T) (z : C → K) :
    (matched id T z).card = Fintype.card L := by
  let p := fun (_ : C) (_ : K) => (Fintype.card K : ℝ)⁻¹
  have k : 0 < (Fintype.card K : ℝ) := by positivity
  have hp (c : C) : mass (p c) = 1 := by
    simp only [p,mass, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ k.ne'
  have hn (y : C → K) : 0 < productMass p y :=
    Finset.prod_pos fun _ _ => inv_pos.mpr k
  have l (y : C → K) := matched_le h (e := id) Function.injective_id y
  apply le_antisymm (l z)
  by_contra! bad
  have t : (∑ y, ((matched id T y).card : ℝ) * productMass p y) <
      ∑ y, (Fintype.card L : ℝ) * productMass p y := by
    apply Finset.sum_lt_sum
    · exact fun y _ => mul_le_mul_of_nonneg_right (by exact_mod_cast l y) (hn y).le
    · exact ⟨z,Finset.mem_univ _,mul_lt_mul_of_pos_right (by exact_mod_cast bad) (hn z)⟩
  rw [← cylinder_sum hp, ← Finset.mul_sum, product_total hp, mul_one] at t
  exact (budget_lower b).not_gt t

lemma saturated_fits (h : Separates L T) (b : Budget (demand L) T)
    {x y : V} (hx : y-x ∈ L) {z : C → K} (ht : Fits (T x) z) : Fits (T y) z := by
  let f : (matched id T z) → L := fun i =>
    ⟨(i : V)-x, h _ _ z ((mem_matched (e := id) (i := (i : V))).mp i.property) ht⟩
  have hf : Function.Injective f := by
    intro u v he
    have p : (u : V)-x = (v : V)-x := congrArg Subtype.val he
    exact Subtype.ext (sub_left_inj.mp p)
  have hg : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨hf, (Fintype.card_coe _).trans (saturated_count h b z)⟩
  obtain ⟨i,hi⟩ := hg.2 (⟨y-x,hx⟩ : L)
  have q : (i : V)-x = y-x := congrArg Subtype.val hi
  rw [← sub_left_inj.mp q]
  exact (mem_matched (e := id) (i := (i : V))).mp i.property

omit [Fintype C] [Fintype K] [Fintype V] in
/-- A prescribed value can be read off from the set of all completions. -/
lemma fits_pin {x y : C → Option K} {s : C → K} (hx : Fits x s)
    (h : ∀ z, Fits x z → Fits y z) (c : C) (a : K) (hy : y c = some a) :
    x c = some a := by
  cases e : x c with
  | none =>
    obtain ⟨b,hb⟩ := exists_ne a
    let z := fun j => if j = c then b else s j
    have hz : Fits x z := by
      intro j u hu
      by_cases hj : j = c
      · rw [hj, e] at hu
        cases hu
      · simpa [z,hj] using hx j u hu
    have p := h z hz c a hy
    exact False.elim (hb (by simpa [z] using p))
  | some u =>
    rw [← hx c u e, h s hx c a hy]

theorem Reader.private (R : Reader L s T) : Private L s T := by
  refine ⟨R.realizes, R.separates, ?_⟩
  intro x y h
  funext c
  have h' : y-x ∈ L := by simpa using L.neg_mem h
  cases e : T y c with
  | some a =>
    exact fits_pin (R.realizes x) (fun _ => saturated_fits R.separates R.budget h') c a e
  | none =>
    cases f : T x c with
    | none => rfl
    | some a =>
      have p := fits_pin (R.realizes y) (fun _ => saturated_fits R.separates R.budget h) c a f
      rw [e] at p
      cases p

end ExactStorage
end
