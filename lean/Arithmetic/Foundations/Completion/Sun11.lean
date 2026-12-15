import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two finite-dimensional bounds used in the rank-cone and span-program arguments. -/
namespace RankApplications

/-- Iterate the dimension estimate on the sums of translates at powers of two.
The error is linear in the number of doublings after normalization. -/
theorem dyadic_sum (a : ℕ → ℕ) (s E : ℕ) (h0 : a 1 = s)
    (hstep : ∀ j : ℕ, 0 < j → 2 * a j ≤ a (2 * j) + 2 * j * E) (L : ℕ) :
    2 ^ L * s ≤ a (2 ^ L) + L * 2 ^ L * E := by
  induction L with
  | zero => simp [h0]
  | succ L ih =>
    have step := hstep (2 ^ L) (by positivity)
    rw [pow_succ']
    calc
      _ = 2 * (2 ^ L * s) := by ring
      _ ≤ 2 * (a (2 ^ L) + L * 2 ^ L * E) := Nat.mul_le_mul_left 2 ih
      _ = 2 * a (2 ^ L) + 2 * (L * 2 ^ L * E) := by ring
      _ ≤ (a (2 * 2 ^ L) + 2 * 2 ^ L * E) + 2 * (L * 2 ^ L * E) :=
        Nat.add_le_add_right step _
      _ = _ := by ring

theorem dyadic_bound (a : ℕ → ℕ) (s E D : ℕ) (h0 : a 1 = s)
    (hstep : ∀ j : ℕ, 0 < j → 2 * a j ≤ a (2 * j) + 2 * j * E)
    (hb : ∀ j, a j ≤ D) (L : ℕ) :
    2 ^ L * s ≤ D + L * 2 ^ L * E :=
  (dyadic_sum a s E h0 hstep L).trans (Nat.add_le_add_right (hb _) _)

/-- Uniform vanishing estimate. Given a desired ratio 1/k, it suffices that the
error ratio be at most 1/(2*k*L), where 2^L ≥ 2*k. -/
theorem small_error (a : ℕ → ℕ) (s E D k L : ℕ) (h0 : a 1 = s)
    (hstep : ∀ j : ℕ, 0 < j → 2 * a j ≤ a (2 * j) + 2 * j * E)
    (hb : ∀ j, a j ≤ D) (hL : 2 * k ≤ 2 ^ L) (he : 2 * k * L * E ≤ D) :
    k * s ≤ D := by
  have a1 := Nat.mul_le_mul_left (2 * k) (dyadic_bound a s E D h0 hstep hb L)
  have a2 := Nat.mul_le_mul_right D hL
  have a3 := Nat.mul_le_mul_left (2 ^ L) he
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * 2 ^ L by positivity)
  linarith

open Module Submodule

section
variable {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- For each essential subspace, choose a vector outside the sum of the others. -/
theorem private_vectors (E : ι → Submodule K W)
    (h : ∀ i, ¬ E i ≤ ⨆ j, ⨆ (_ : j ≠ i), E j) :
    ∃ v : ι → W, (∀ i, v i ∈ E i) ∧ LinearIndependent K v := by
  classical
  have witness (i : ι) : ∃ x ∈ E i, x ∉ ⨆ j, ⨆ (_ : j ≠ i), E j := by
    by_contra! h'
    exact h i (fun _ hx => h' _ hx)
  choose v hv hmiss using witness
  refine ⟨v, hv, linearIndependent_iff_notMem_span.mpr ?_⟩
  intro i hi
  apply hmiss i
  apply (span_le.mpr ?_) hi
  rintro _ ⟨j, hj, rfl⟩
  exact (le_iSup_of_le j (le_iSup_of_le hj.2 le_rfl) :
    E j ≤ ⨆ l, ⨆ (_ : l ≠ i), E l) (hv j)

/-- The bound uses the rank of the sum, even when the ambient space is larger. -/
theorem essential_count [Fintype ι] [FiniteDimensional K W] (E : ι → Submodule K W)
    (h : ∀ i, ¬ E i ≤ ⨆ j, ⨆ (_ : j ≠ i), E j) :
    Fintype.card ι ≤ finrank K (⨆ i, E i : Submodule K W) := by
  obtain ⟨v, hv, hlin⟩ := private_vectors E h
  apply (linearIndependent_iff_card_le_finrank_span.mp hlin).trans
  apply Submodule.finrank_mono
  apply span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup E i) (hv i)

end
end RankApplications

namespace SunEstimate
open Module Submodule
noncomputable section

variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]

def d (X : Submodule K W) := finrank K X

def excess (X Y : Submodule K W) := d (X ⊔ Y) - d Y

lemma mono {X Y : Submodule K W} (h : X ≤ Y) : d X ≤ d Y := finrank_mono h

lemma measure (X Y : Submodule K W) : d (X ⊔ Y) + d (X ⊓ Y) = d X + d Y :=
  X.finrank_sup_add_finrank_inf_eq Y

lemma excess_add (X Y : Submodule K W) : excess X Y + d Y = d (X ⊔ Y) :=
  Nat.sub_add_cancel (mono le_sup_right)

lemma excess_sup (X Y A B : Submodule K W) :
    excess (X ⊔ Y) (A ⊔ B) ≤ excess X A + excess Y B := by
  have h := excess_add (X ⊔ Y) (A ⊔ B)
  rw [sup_sup_sup_comm X Y A B] at h
  have m := mono (show A ⊓ B ≤ (X ⊔ A) ⊓ (Y ⊔ B) from inf_le_inf le_sup_right le_sup_right)
  linarith [excess_add X A, excess_add Y B, measure A B, measure (X ⊔ A) (Y ⊔ B)]

lemma triangle (X Y Z : Submodule K W) :
    excess X Z ≤ excess X Y + excess Y Z := by
  have u := mono (show X ⊔ Z ≤ (X ⊔ Y) ⊔ (Y ⊔ Z) from sup_le_sup le_sup_left le_sup_right)
  have v := mono (show Y ≤ (X ⊔ Y) ⊓ (Y ⊔ Z) from le_inf le_sup_right le_sup_left)
  linarith [excess_add X Z, excess_add X Y, excess_add Y Z, measure (X ⊔ Y) (Y ⊔ Z)]

variable (M T : W ≃ₗ[K] W) (S P : Submodule K W)

def act (T : W ≃ₗ[K] W) (S : Submodule K W) := S.map T.toLinearMap

omit [FiniteDimensional K W] in
lemma act_sup (X Y : Submodule K W) :
    act T (X ⊔ Y) = act T X ⊔ act T Y := Submodule.map_sup _ _ _

omit [FiniteDimensional K W] in
lemma act_bot : act T ⊥ = ⊥ := Submodule.map_bot _

omit [FiniteDimensional K W] in
lemma d_act (X : Submodule K W) : d (act T X) = d X :=
  (X.equivMapOfInjective T.toLinearMap T.injective).finrank_eq.symm

omit [FiniteDimensional K W] in
lemma excess_act (X Y : Submodule K W) :
    excess (act T X) (act T Y) = excess X Y := by
  unfold excess
  rw [← act_sup, d_act, d_act]

def defect : W →ₗ[K] W := M.toLinearMap.comp T.toLinearMap -
  T.toLinearMap.comp (T.toLinearMap.comp M.toLinearMap)

lemma commute (X : Submodule K W) :
    excess (act M (act T X)) (act T (act T (act M X))) ≤ d (LinearMap.range (defect M T)) := by
  let Y := act T (act T (act M X))
  let R := LinearMap.range (defect M T)
  have h : act M (act T X) ≤ R ⊔ Y := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h1 : M (T x) - T (T (M x)) ∈ R := LinearMap.mem_range_self (defect M T) x
    have h2 : T (T (M x)) ∈ Y := ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    simpa using (Submodule.add_mem_sup h1 h2)
  have e := mono (sup_le h le_sup_right : act M (act T X) ⊔ Y ≤ R ⊔ Y)
  change excess (act M (act T X)) Y ≤ d R
  linarith [measure R Y, excess_add (act M (act T X)) Y]

/-- Sums of all translates and of even translates, respectively. -/
def orbit : ℕ → Submodule K W
  | 0 => ⊥
  | n + 1 => S ⊔ act T (orbit n)

def evenOrbit : ℕ → Submodule K W
  | 0 => ⊥
  | n + 1 => S ⊔ act T (act T (evenOrbit n))

omit [FiniteDimensional K W] in
lemma orbit_twice (j : ℕ) :
    orbit T S (2 * j) = evenOrbit T S j ⊔ act T (evenOrbit T S j) := by
  induction j with
  | zero => simp [orbit, evenOrbit, act_bot]
  | succ j ih =>
    rw [Nat.mul_succ, orbit, orbit, ih, evenOrbit]
    simp only [act_sup]
    ac_rfl

lemma conjugate_bound (j : ℕ) :
    excess (act M (orbit T S j)) (evenOrbit T S j) ≤
    j * (d (LinearMap.range (defect M T)) + excess (act M S) S) := by
  induction j with
  | zero => simp [orbit, evenOrbit, act_bot, excess]
  | succ j ih =>
    rw [orbit, evenOrbit, act_sup, Nat.succ_mul]
    apply (excess_sup _ _ _ _).trans
    have e := triangle (act M (act T (orbit T S j)))
      (act T (act T (act M (orbit T S j)))) (act T (act T (evenOrbit T S j)))
    rw [excess_act, excess_act] at e
    linarith [commute M T (orbit T S j)]

lemma even_bound (j : ℕ) :
    excess (evenOrbit T S j) P ≤ j * (excess S P + excess (act T (act T P)) P) := by
  induction j with
  | zero => simp [evenOrbit, excess]
  | succ j ih =>
    rw [evenOrbit, Nat.succ_mul]
    have e := triangle (act T (act T (evenOrbit T S j))) (act T (act T P)) P
    rw [excess_act, excess_act] at e
    have f := excess_sup S (act T (act T (evenOrbit T S j))) P P
    rw [sup_idem] at f
    linarith

lemma overlap (B : Submodule K W) :
    d (B ⊓ act T B) ≤ 2 * excess B P + d (P ⊓ act T P) := by
  have g := mono (show P ⊔ act T P ≤ (B ⊔ P) ⊔ (act T B ⊔ act T P)
    from sup_le_sup le_sup_right le_sup_right)
  have u := mono (show B ⊓ act T B ≤ (B ⊔ P) ⊓ (act T B ⊔ act T P)
    from inf_le_inf le_sup_left le_sup_left)
  have z := measure (B ⊔ P) (act T B ⊔ act T P)
  rw [← act_sup, d_act] at z
  have y := measure P (act T P)
  rw [d_act] at y
  rw [← act_sup] at g u
  linarith [excess_add B P]

def error := d (LinearMap.range (defect M T)) + excess (act M S) S +
  excess S P + excess (act T (act T P)) P + d (P ⊓ act T P)

theorem step (j : ℕ) (hj : 0 < j) :
    2 * d (orbit T S j) ≤ d (orbit T S (2 * j)) + 2 * j * error M T S P := by
  rw [orbit_twice]
  have c := conjugate_bound M T S j
  have e := even_bound T S P j
  have b := overlap T P (evenOrbit T S j)
  have m := measure (evenOrbit T S j) (act T (evenOrbit T S j))
  rw [d_act] at m
  have i := mono (show act M (orbit T S j) ≤ act M (orbit T S j) ⊔ evenOrbit T S j
    from le_sup_left)
  rw [d_act] at i
  have jh := Nat.le_mul_of_pos_left (d (P ⊓ act T P)) hj
  unfold error
  linarith [excess_add (act M (orbit T S j)) (evenOrbit T S j)]

theorem bound (L : ℕ) :
    2 ^ L * d S ≤ finrank K W + L * 2 ^ L * error M T S P := by
  refine RankApplications.dyadic_bound (fun j => d (orbit T S j)) _ _ _ ?_
    (step M T S P) (fun j => Submodule.finrank_le (orbit T S j)) L
  simp [orbit, act_bot]

theorem vanishing_bound (k L : ℕ) (hL : 2 * k ≤ 2 ^ L)
    (h : 2 * k * L * error M T S P ≤ finrank K W) :
    k * d S ≤ finrank K W := by
  refine RankApplications.small_error (fun j => d (orbit T S j)) _ _ _ k L ?_
    (step M T S P) (fun j => Submodule.finrank_le (orbit T S j)) hL h
  simp [orbit, act_bot]

end
end SunEstimate

namespace RankApplications
open Module

/-- It suffices to keep at most rank-many labels to retain the whole sum.
Apply this to the subspaces released by negative literals. -/
theorem spanning_labels {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype ι] (E : ι → Submodule K W) :
    ∃ Z : Finset ι, Z.card ≤ finrank K (⨆ i, E i : Submodule K W) ∧
      (⨆ i : Z, E i) = ⨆ i, E i := by
  classical
  let total (A : Finset ι) := ⨆ i : A, E i
  let family := Finset.univ.filter (fun A : Finset ι => total A = ⨆ i, E i)
  have char (A) : A ∈ family ↔ total A = ⨆ i, E i := by simp [family]
  have span_le (A : Finset ι) : total A ≤ ⨆ i, E i :=
    iSup_le (fun i : A => le_iSup E (i : ι))
  have hu : Finset.univ ∈ family := by
    apply (char _).mpr
    exact le_antisymm (span_le _) (iSup_le (fun i =>
      le_iSup (fun j : (Finset.univ : Finset ι) => E j) ⟨i, Finset.mem_univ i⟩))
  obtain ⟨Z, hZ, hmin⟩ := family.exists_min_image Finset.card ⟨_, hu⟩
  have hz := (char _).mp hZ
  refine ⟨Z, ?_, hz⟩
  rw [← hz, ← Fintype.card_coe Z]
  apply essential_count (fun i : Z => E i)
  intro i he
  let A := Z.erase (i : ι)
  have others (j : Z) (hj : j ≠ i) : E j ≤ total A := by
    have hji : (j : ι) ≠ (i : ι) := fun e => hj (Subtype.ext e)
    exact le_iSup (fun u : A => E u) ⟨j, Finset.mem_erase.mpr ⟨hji,j.property⟩⟩
  have h : total Z ≤ total A := by
    apply iSup_le
    intro j
    by_cases hj : j = i
    · subst j
      exact he.trans (iSup_le fun u => iSup_le (others u))
    · exact others j hj
  have ha : A ∈ family := (char A).mpr (le_antisymm (span_le A) (hz ▸ h))
  exact (Finset.card_erase_lt_of_mem i.property).not_ge (hmin A ha)

end RankApplications
