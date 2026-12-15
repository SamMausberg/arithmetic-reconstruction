import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Prod
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Cyclic necessity and the finite test for the largest reduction ideal

Work on a filtered module M over R. The intended M is Sₙ[1/u] over R = Sₙ.
The operator T is σ-semilinear, the filtration U d is u^d Sₙ, and the input
to the orbit test is y = z/E. We index cyclic coordinates from
zero and write L = m + 1.

* `Block.exact_test` compares the cyclic block with the first L orbit terms.
* `Arithmetic.two_tests` constructs the finite projection, proves the
  greatest-ideal characterization for one cyclic block size and derives
  the shorter n(s-c) recursion from the coefficient cardinality.
* `Arithmetic.I_le_J`, `Arithmetic.J_le_C` and `Arithmetic.constant_zero`
  give the staircase inclusions and the constant-term argument.

The hypotheses on the arithmetic model are explicit. The statements here
do not assume or prove a classification of finite flat group schemes.
-/

namespace Depth18

open Function

/-- A single positive period L = m + 1 works for all initial states. -/
theorem period {F : Type*} [Finite F] (P : F → F) :
    ∃ m : ℕ, P^[m] = P^[m + (m + 1)] := by
  let f : ℕ → F → F := fun n => P^[n]
  have hn : ¬Injective f := fun h => Infinite.not_finite (Finite.of_injective f h)
  obtain ⟨a, b, he, hn⟩ := not_injective_iff.mp hn
  have hd : ∃ i d : ℕ, 0 < d ∧ P^[i] = P^[i + d] := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨a, b - a, by omega, by rw [Nat.add_sub_of_le h.le]; exact he⟩
    · exact ⟨b, a - b, by omega, by rw [Nat.add_sub_of_le h.le]; exact he.symm⟩
  obtain ⟨i, d, hd, hi⟩ := hd
  have step (k : ℕ) (hk : i ≤ k) : P^[k] = P^[k + d] := by
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    rw [ht, Nat.add_comm i t, Nat.add_assoc, iterate_add P t i, iterate_add P t (i + d), hi]
  let m := (i + 1) * d - 1
  have hm := Nat.le_mul_of_pos_right (i + 1) hd
  have reps (r : ℕ) : P^[m] = P^[m + r * d] := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact ih.trans (step _ (by unfold m; omega))
  exact ⟨m, by simpa only [show m + 1 = (i + 1) * d by unfold m; omega] using reps (i + 1)⟩

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {σ : R →+* R}

/-- From stage s onward one application gains at least one level. -/
structure Filtration (σ : R →+* R) (M : Type*) [AddCommGroup M] [Module R M] where
  T : M →ₛₗ[σ] M
  U : ℕ → Submodule R M
  anti : Antitone U
  s : ℕ
  gain : ∀ d, s ≤ d → ∀ x ∈ U d, T x ∈ U (d + 1)

namespace Filtration

variable (A : Filtration σ M) (c : ℕ)

/-- The orbit criterion on the divided input y = z/E. -/
def Good (y : M) : Prop :=
  (∀ i : ℕ, A.T^[i] y ∈ A.U c) ∧
  ∀ d : ℕ, ∃ j : ℕ, ∀ i ≥ j, A.T^[i] y ∈ A.U d

theorem preserves {y : M} (hy : y ∈ A.U A.s) : A.T y ∈ A.U A.s :=
  A.anti (Nat.le_succ A.s) (A.gain A.s le_rfl y hy)

theorem tail {y : M} (hy : y ∈ A.U A.s) (i : ℕ) :
    A.T^[i] y ∈ A.U (A.s + i) := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [iterate_succ_apply']
    exact A.gain _ (Nat.le_add_right _ _) _ ih

/-- Once a prefix has reached depth s, all subsequent levels follow. -/
theorem of_prefix (hc : c ≤ A.s) {y : M} (j : ℕ)
    (h : ∀ i < j, A.T^[i] y ∈ A.U c) (hj : A.T^[j] y ∈ A.U A.s) :
    A.Good c y := by
  constructor
  · intro i
    rcases lt_or_ge i j with hi | hi
    · exact h i hi
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm, iterate_add_apply]
      exact A.anti (by omega : c ≤ A.s + t) (A.tail hj t)
  · intro d
    refine ⟨j + d, fun i hi => ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ i by omega)
    rw [Nat.add_comm, iterate_add_apply]
    exact A.anti (by omega : d ≤ A.s + t) (A.tail hj t)

/-- Submodules K₀ = U s and K_{j+1} = U c ∩ T⁻¹(K_j). -/
def K : ℕ → Submodule R M
  | 0 => A.U A.s
  | j + 1 => A.U c ⊓ (K j).comap A.T

theorem mem_K (j : ℕ) (y : M) :
    y ∈ A.K c j ↔ (∀ i < j, A.T^[i] y ∈ A.U c) ∧ A.T^[j] y ∈ A.U A.s := by
  induction j generalizing y with
  | zero => simp [K]
  | succ j ih =>
    change (y ∈ A.U c ∧ A.T y ∈ A.K c j) ↔ _
    rw [ih, iterate_succ_apply]
    constructor
    · rintro ⟨hy, h, hj⟩
      refine ⟨?_, hj⟩
      rintro (_ | i) hi
      · exact hy
      · exact h i (by omega)
    · rintro ⟨h, hj⟩
      exact ⟨h 0 (by omega), fun i hi => h (i + 1) (by omega), hj⟩

theorem K_le (hc : c ≤ A.s) (j : ℕ) : A.K c j ≤ A.U c := by
  cases j with
  | zero => exact A.anti hc
  | succ j => exact inf_le_left

theorem K_mono (hc : c ≤ A.s) : Monotone (A.K c) := by
  apply monotone_nat_of_le_succ
  intro j
  induction j with
  | zero => exact fun _ hy => ⟨A.anti hc hy, A.preserves hy⟩
  | succ j ih => exact fun _ hy => ⟨hy.1, ih hy.2⟩

theorem good_iff_exists (hc : c ≤ A.s) (y : M) :
    A.Good c y ↔ ∃ j, y ∈ A.K c j := by
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨j, hj⟩ := ht A.s
    exact ⟨j, (A.mem_K c j y).mpr ⟨fun i _ => h i, hj j le_rfl⟩⟩
  · rintro ⟨j, hj⟩
    exact (A.mem_K c j y).mp hj |>.elim (A.of_prefix c hc j)

/-- An equality at a single step forces every later stage to coincide. -/
theorem stable {j : ℕ} (he : A.K c j = A.K c (j + 1)) (i : ℕ) (hi : j ≤ i) :
    A.K c i = A.K c j := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i _ ih =>
    calc
      A.K c (i + 1) = A.U c ⊓ (A.K c i).comap A.T := rfl
      _ = A.K c (j + 1) := by rw [ih]; rfl
      _ = A.K c j := he.symm

/-- A rank of height h on the interval [U s, U c] bounds stabilization.
For the arithmetic application one uses Witt length modulo U s. -/
theorem stabilize (hc : c ≤ A.s) (rank : Submodule R M → ℕ) (h : ℕ)
    (strict : ∀ X Y, A.U A.s ≤ X → X < Y → Y ≤ A.U c → rank X < rank Y)
    (bound : ∀ X, A.U A.s ≤ X → X ≤ A.U c → rank X ≤ h) :
    A.K c h = A.K c (h + 1) := by
  by_contra hn
  have low (j : ℕ) : A.U A.s ≤ A.K c j := A.K_mono c hc (Nat.zero_le j)
  have inc (j : ℕ) (hj : j ≤ h) : A.K c j < A.K c (j + 1) := by
    apply lt_of_le_of_ne (A.K_mono c hc (Nat.le_succ _))
    intro e
    exact hn ((A.stable c e h hj).trans (A.stable c e (h + 1) (by omega)).symm)
  have lb (i : ℕ) (hi : i ≤ h + 1) : i ≤ rank (A.K c i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have ht := strict _ _ (low i) (inc i (by omega)) (A.K_le c hc (i + 1))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) ht)
  exact Nat.not_succ_le_self h ((lb _ le_rfl).trans (bound _ (low _) (A.K_le c hc _)))

theorem finite_test (hc : c ≤ A.s) {h : ℕ} (he : A.K c h = A.K c (h + 1)) (y : M) :
    A.Good c y ↔ y ∈ A.K c h := by
  rw [A.good_iff_exists c hc]
  constructor
  · rintro ⟨j, hj⟩
    rcases le_total j h with hle | hle
    · exact A.K_mono c hc hle hj
    · rwa [A.stable c he j hle] at hj
  · exact fun hy => ⟨h, hy⟩

section Cyclic

variable {F : Type*} (π : M → F)

/-- Only the steps staying in U c need to be defined on the finite quotient.
A total function P extending those steps exists by preservation of U s. -/
theorem projected
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s) :
    ∃ P : F → F, ∀ x ∈ A.U c, A.T x ∈ A.U c → P (π x) = π (A.T x) := by
  classical
  let lifts (q : F) (x : M) := x ∈ A.U c ∧ A.T x ∈ A.U c ∧ π x = q
  let P (q : F) := if h : ∃ x, lifts q x then π (A.T h.choose) else q
  refine ⟨P, ?_⟩
  intro x hx htx
  have h : ∃ y, lifts (π x) y := ⟨x, hx, htx, rfl⟩
  dsimp [P]
  rw [dif_pos h]
  obtain ⟨hy, hty, he⟩ := h.choose_spec
  apply (hq _ hty _ htx).mpr
  rw [← map_sub]
  exact A.preserves ((hq _ hy _ hx).mp he)

/-- Zero-based cyclic equations for a column of length 2(m+1). -/
def Cycle (m : ℕ) (y : M) : Prop :=
  ∃ x : ℕ → M, (∀ i ≤ m + (m + 1), x i ∈ A.U c) ∧
    (∀ i < m + (m + 1), x (i + 1) = A.T (x i)) ∧
    y = x 0 - A.T (x (m + (m + 1)))

/-- Subtracting the two halves of the cyclic column recovers the orbit
modulo U s. In particular the last difference vanishes modulo U s. -/
theorem cycle_prefix
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s)
    (P : F → F) (hp : ∀ x ∈ A.U c, A.T x ∈ A.U c → P (π x) = π (A.T x))
    (m : ℕ) (hm : P^[m] = P^[m + (m + 1)]) (hc : c ≤ A.s)
    {y : M} (hy : A.Cycle c m y) : y ∈ A.K c m := by
  obtain ⟨x, hx, ht, h0⟩ := hy
  have orbit (i : ℕ) (hi : i ≤ m + (m + 1)) : π (x i) = P^[i] (π (x 0)) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hstep := ht i (by omega)
      rw [iterate_succ_apply', ← ih (by omega), hstep]
      exact (hp _ (hx i (by omega)) (hstep ▸ hx _ hi)).symm
  have mid : x m - x (m + (m + 1)) ∈ A.U A.s := by
    apply (hq _ (hx _ (by omega)) _ (hx _ le_rfl)).mp
    rw [orbit m (by omega), orbit _ le_rfl, hm]
  have approx (i : ℕ) (hi : i ≤ m) :
      A.T^[i] y - (x i - x (i + (m + 1))) ∈ A.U A.s := by
    induction i with
    | zero =>
      rw [iterate_zero_apply, h0, Nat.zero_add, ht m (by omega)]
      have e := A.preserves mid
      rw [map_sub] at e
      convert e using 1
      abel
    | succ i ih =>
      have e := A.preserves (ih (by omega))
      rw [map_sub, map_sub] at e
      rw [iterate_succ_apply', ht i (by omega),
        show i.succ + (m + 1) = (i + (m + 1)) + 1 by omega, ht _ (by omega)]
      exact e
  apply (A.mem_K c m y).mpr
  constructor
  · intro i hi
    have hx' := (A.U c).sub_mem (hx i (by omega)) (hx (i + (m + 1)) (by omega))
    exact ((A.U c).sub_mem_iff_left hx').mp (A.anti hc (approx i hi.le))
  · exact ((A.U A.s).sub_mem_iff_left mid).mp (approx m le_rfl)

/-- There is one column size which forces every divided input y solving
the cyclic equations into the convergent orbit submodule. -/
theorem cyclic_necessity [Finite F] (hc : c ≤ A.s)
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s) :
    ∃ m : ℕ, ∀ y, A.Cycle c m y → A.Good c y := by
  obtain ⟨P, hp⟩ := A.projected c π hq
  obtain ⟨m, hm⟩ := period P
  refine ⟨m, fun y hy => (A.good_iff_exists c hc y).mpr ⟨m, ?_⟩⟩
  exact A.cycle_prefix c π hq P hp m hm hc hy

end Cyclic

end Filtration

/-- The two linear maps R → M are inclusion and division by E. -/
structure Division (A : Filtration σ M) (E : R) where
  inc : R →ₗ[R] M
  div : R →ₗ[R] M
  inj : Injective inc
  cancel : ∀ x, div (E * x) = inc x
  twist : ∀ x, A.T (inc x) = div (σ x)

namespace Division

variable {A : Filtration σ M} {E : R} (D : Division A E) (c : ℕ)

theorem mul_div (z : R) : E • D.div z = D.inc z := by
  rw [← map_smul, smul_eq_mul, D.cancel]

include D in
theorem regular : IsLeftRegular E := by
  intro x y h
  change E * x = E * y at h
  apply D.inj
  rw [← D.cancel, ← D.cancel y, h]

theorem div_injective : Injective D.div := by
  intro x y h
  apply D.inj
  rw [← D.mul_div, ← D.mul_div y, h]

theorem shift (z : R) : D.div (σ z) = σ E • A.T (D.div z) := by
  rw [← D.twist, ← D.mul_div, LinearMap.map_smulₛₗ]

theorem orbit_smul (a : R) (x : M) (i : ℕ) :
    A.T^[i] (a • x) = σ^[i] a • A.T^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', iterate_succ_apply' _ i x, iterate_succ_apply' σ,
      ih, LinearMap.map_smulₛₗ]

/-- Define the ideal directly by convergence, independently of a rank bound. -/
def C (hc : c ≤ A.s) : Ideal R where
  carrier := {z | A.Good c (D.div z)}
  zero_mem' := by
    change A.Good c (D.div 0)
    rw [map_zero]
    exact (A.good_iff_exists c hc _).mpr ⟨0, (A.K c 0).zero_mem⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨i, hi⟩ := (A.good_iff_exists c hc _).mp hx
    obtain ⟨j, hj⟩ := (A.good_iff_exists c hc _).mp hy
    change A.Good c (D.div (x + y))
    rw [map_add]
    exact (A.good_iff_exists c hc _).mpr ⟨max i j,
      (A.K c _).add_mem (A.K_mono c hc (le_max_left i j) hi)
        (A.K_mono c hc (le_max_right i j) hj)⟩
  smul_mem' := by
    intro a x hx
    obtain ⟨i, hi⟩ := (A.good_iff_exists c hc _).mp hx
    change A.Good c (D.div (a • x))
    rw [map_smul]
    exact (A.good_iff_exists c hc _).mpr ⟨i, (A.K c i).smul_mem _ hi⟩

variable (hc : c ≤ A.s)

theorem C_le : D.C c hc ≤ (A.U c).comap D.inc := by
  intro z hz
  change A.Good c (D.div z) at hz
  change D.inc z ∈ A.U c
  rw [← D.mul_div]
  exact (A.U c).smul_mem _ (hz.1 0)

theorem C_stable {z : R} (hz : z ∈ D.C c hc) : σ z ∈ D.C c hc := by
  change A.Good c (D.div z) at hz
  change A.Good c (D.div (σ z))
  rw [D.shift]
  constructor
  · intro i
    rw [orbit_smul]
    exact (A.U c).smul_mem _ (hz.1 (i + 1))
  · intro d
    obtain ⟨j, hj⟩ := hz.2 d
    refine ⟨j, fun i hi => ?_⟩
    rw [orbit_smul]
    exact (A.U d).smul_mem _ (hj (i + 1) (by omega))

theorem C_eq_of_stable {h : ℕ} (he : A.K c h = A.K c (h + 1))
    (hint : A.U c ≤ LinearMap.range D.inc) (z : R) :
    z ∈ D.C c hc ↔ ∃ x, z = E * x ∧ D.inc x ∈ A.K c h := by
  change A.Good c (D.div z) ↔ _
  rw [A.finite_test c hc he]
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := hint (A.K_le c hc _ hz)
    exact ⟨x, D.div_injective (by rw [D.cancel, hx]), hx.symm ▸ hz⟩
  · rintro ⟨x, rfl, hx⟩
    rwa [D.cancel]

/-- For rank bounded by n(s-c), the ideal is precisely E times the last
stage of the recursion, under the inclusion of R into the localization. -/
theorem C_eq (n : ℕ) (rank : Submodule R M → ℕ)
    (strict : ∀ X Y, A.U A.s ≤ X → X < Y → Y ≤ A.U c → rank X < rank Y)
    (bound : ∀ X, A.U A.s ≤ X → X ≤ A.U c → rank X ≤ n * (A.s - c))
    (hint : A.U c ≤ LinearMap.range D.inc) (z : R) :
    z ∈ D.C c hc ↔ ∃ x, z = E * x ∧ D.inc x ∈ A.K c (n * (A.s - c)) := by
  exact D.C_eq_of_stable c hc (A.stabilize c hc rank _ strict bound) hint z

end Division

namespace Block

/-- The cyclic block has l+1 coordinates. -/
abbrev V (R : Type*) (l : ℕ) := (Fin (l + 1) → R) × R

variable {l : ℕ}

def prev (i : Fin (l + 1)) : Fin (l + 1) :=
  Fin.cases (Fin.last l) (fun j => j.castSucc) i

theorem prev_injective : Injective (prev (l := l)) := by
  intro i j h
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [prev] at h ⊢
  · exact False.elim ((Fin.castSucc_ne_last _) h.symm)
  · exact h

/-- The additive Frobenius of the upper triangular test object. -/
def F (σ : R →+* R) (E z : R) (w : V R l) : V R l :=
  (fun i => σ (w.1 (prev i)) + if i = 0 then z * σ w.2 else 0, E * σ w.2)

theorem basis_step (σ : R →+* R) (E : R) (i : Fin (l + 1)) :
    F σ E 0 (Pi.single (prev i) 1, 0) = (Pi.single i 1, 0) := by
  apply Prod.ext
  · funext j
    simp [F, Pi.single_apply, prev_injective.eq_iff, apply_ite σ]
  · simp [F]

/-- A separated ideal filtration on which Eσ increases depth.
In the intended ring this is the maximal-ideal filtration. -/
structure Separated (σ : R →+* R) (E : R) where
  J : ℕ → Ideal R
  base : ∀ x, x ∈ J 0
  step : ∀ i x, x ∈ J i → E * σ x ∈ J (i + 1)
  sep : ∀ x, (∀ i, x ∈ J i) → x = 0

variable {E z : R} (H : Separated σ E) (f : V R l →ₗ[R] V R l)
  (hf : ∀ w, f (F σ E 0 w) = F σ E z (f w))

include H hf in
theorem lower_zero (v : Fin (l + 1) → R) : (f (v, 0)).2 = 0 := by
  have hb (j : ℕ) (i : Fin (l + 1)) : (f (Pi.single i 1, 0)).2 ∈ H.J j := by
    induction j generalizing i with
    | zero => exact H.base _
    | succ j ih =>
      rw [← basis_step σ E i, hf]
      exact H.step _ _ (ih (prev i))
  have sum : (v, (0 : R)) = ∑ i, v i • ((Pi.single i 1, 0) : V R l) := by
    apply Prod.ext
    · funext j
      simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [sum, map_sum, Prod.snd_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul]
  change v i * (f (Pi.single i 1, 0)).2 = 0
  rw [H.sep _ (fun j => hb j i), mul_zero]


include hf in
theorem last_column :
    E • f (0, 1) = F σ E z (f (0, 1)) := by
  rw [← hf, ← map_smul]
  congr 1
  apply Prod.ext
  · funext i
    simp [F]
  · simp [F]

include H hf in
theorem last_unit (surj : Surjective f) (reg : IsLeftRegular E) :
    ∃ a : R, a * (f (0, 1)).2 = 1 ∧ σ a = a := by
  obtain ⟨⟨v, a⟩, h⟩ := surj (0, 1)
  have d : (f (0, 1)).2 = σ (f (0, 1)).2 :=
    reg (congrArg Prod.snd (last_column f hf))
  have ha : a * (f (0, 1)).2 = 1 := by
    rw [show (v, a) = (v, (0 : R)) + a • ((0, 1) : V R l) by simp, map_add,
      map_smul] at h
    have he := congrArg Prod.snd h
    change (f (v, 0)).2 + a * (f (0, 1)).2 = 1 at he
    rwa [lower_zero H f hf, zero_add] at he
  refine ⟨a, ha, ?_⟩
  apply (isUnit_of_mul_eq_one _ _ (by rw [mul_comm]; exact ha) :
    IsUnit (f (0, 1)).2).mul_left_cancel
  rw [mul_comm _ (σ a), mul_comm _ a, ha, d, ← map_mul]
  rw [ha, map_one]

include H hf in
/-- The off-diagonal coordinates divided by the fixed unit solve the
cycle, with the same precision on the normalized column. -/
theorem column_cycle {A : Filtration σ M} (D : Division A E)
    (surj : Surjective f) (c m : ℕ) (hl : l = m + (m + 1))
    (hc : ∀ i, D.inc ((f (0, 1)).1 i) ∈ A.U c) :
    A.Cycle c m (D.div z) := by
  obtain ⟨a, ha, hs⟩ := last_unit H f hf surj D.regular
  let v := (f (0, 1)).1
  let x (i : ℕ) : M := if hi : i ≤ l then D.inc (a * v ⟨i, by omega⟩) else 0
  have hx (i : ℕ) (hi : i ≤ l) : x i = D.inc (a * v ⟨i, by omega⟩) := by
    simp [x, hi]
  have hv (i : Fin (l + 1)) : E * v i =
      σ (v (prev i)) + if i = 0 then z * σ (f (0, 1)).2 else 0 :=
    congrArg (fun w => w.1 i) (last_column f hf)
  have hd : σ (f (0, 1)).2 = (f (0, 1)).2 :=
    D.regular (congrArg Prod.snd (last_column f hf)).symm
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i hi
    rw [hx _ (by omega), ← smul_eq_mul, map_smul]
    exact (A.U c).smul_mem _ (hc _)
  · intro i hi
    let j : Fin l := ⟨i, by omega⟩
    have he := hv j.succ
    rw [if_neg (Fin.succ_ne_zero j), add_zero] at he
    rw [hx _ (by omega), hx _ (by omega), D.twist, ← D.cancel, map_mul σ, hs]
    change D.div (E * (a * v j.succ)) = D.div (a * σ (v j.castSucc))
    rw [mul_left_comm, he]
    rfl
  · rw [← hl, hx _ le_rfl, hx 0 (by omega), D.twist, ← D.cancel, map_mul σ, hs]
    change D.div z = D.div (E * (a * v 0)) - D.div (a * σ (v (Fin.last l)))
    have he := hv 0
    rw [if_pos rfl, hd] at he
    rw [mul_left_comm, he, mul_add, mul_left_comm a z, ha, mul_one, map_add]
    change D.div z = D.div (a * σ (v (Fin.last l))) + D.div z -
      D.div (a * σ (v (Fin.last l)))
    abel


variable {A : Filtration σ M} (D : Division A E) (c : ℕ)

/-- Existence of the required intertwiner on the single cyclic test block.
At c = 0 the column condition is automatic when U 0 contains R. -/
def Pass (l : ℕ) (z : R) : Prop :=
  ∃ f : V R l →ₗ[R] V R l, Bijective f ∧
    (∀ w, f (F σ E 0 w) = F σ E z (f w)) ∧
    (∀ i, D.inc ((f (0, 1)).1 i) ∈ A.U c)

include H in
/-- Every ideal passing the one cyclic test of the selected size lies in C.
The quantifier over ideals is inside the choice of size. -/
theorem necessary {Q : Type*} [Finite Q] (π : M → Q) (hc : c ≤ A.s)
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s) :
    ∃ m : ℕ, ∀ I : Ideal R, (∀ z ∈ I, Pass D c (m + (m + 1)) z) → I ≤ D.C c hc := by
  obtain ⟨m, hm⟩ := A.cyclic_necessity c π hc hq
  refine ⟨m, fun I hi z hz => hm (D.div z) ?_⟩
  obtain ⟨f, hb, hf, hi⟩ := hi z hz
  exact column_cycle H f hf D hb.2 c m rfl hi

end Block

namespace Filtration

variable (A : Filtration σ M)

/-- Separated completeness of the filtration. The only sequences used
below are Cauchy in the sense displayed here. -/
structure Complete : Prop where
  sep : ∀ x, (∀ d, x ∈ A.U d) → x = 0
  lim : ∀ p : ℕ → M, (∀ d, ∃ j, ∀ i ≥ j, ∀ k ≥ j, p i - p k ∈ A.U d) →
    ∃ x, ∀ d, ∃ j, ∀ i ≥ j, x - p i ∈ A.U d

theorem increments (p : ℕ → M) (d j : ℕ) (h : ∀ i ≥ j, p (i + 1) - p i ∈ A.U d)
    (i : ℕ) (hi : j ≤ i) : p i - p j ∈ A.U d := by
  induction i, hi using Nat.le_induction with
  | base => rw [sub_self]; exact (A.U d).zero_mem
  | succ i hi ih =>
    rw [← sub_add_sub_cancel (p (i + 1)) (p i) (p j)]
    exact (A.U d).add_mem (h i hi) ih

theorem iter_add (i : ℕ) (x y : M) :
    A.T^[i] (x + y) = A.T^[i] x + A.T^[i] y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih, map_add, iterate_succ_apply', iterate_succ_apply']

theorem iter_sub (i : ℕ) (x y : M) :
    A.T^[i] (x - y) = A.T^[i] x - A.T^[i] y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih, map_sub, iterate_succ_apply', iterate_succ_apply']

theorem deep {x : M} {d : ℕ} (hd : A.s ≤ d) (hx : x ∈ A.U d) (i : ℕ) :
    A.T^[i] x ∈ A.U d := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [iterate_succ_apply']
    exact A.anti (Nat.le_succ d) (A.gain d hd _ ih)

/-- The geometric series for the cyclic intertwiner converges. Each of
its translates by an iterate of T remains in the required filtration. -/
theorem solve (complete : A.Complete) (c : ℕ) (hc : c ≤ A.s)
    (q : ℕ) (hq : 0 < q) {y : M} (hy : A.Good c y) :
    ∃ x, x = y + A.T^[q] x ∧ ∀ i : ℕ, A.T^[i] x ∈ A.U c := by
  let G (x : M) := y + A.T^[q] x
  let p (i : ℕ) := G^[i] 0
  have step (i : ℕ) : p (i + 1) = y + A.T^[q] (p i) := iterate_succ_apply' G i 0
  have zero (i : ℕ) : A.T^[i] (0 : M) = 0 :=
    iterate_fixed (show A.T (0 : M) = 0 from map_zero A.T) i
  have diff (i : ℕ) : p (i + 1) - p i = A.T^[i * q] y := by
    induction i with
    | zero =>
      rw [step, show p 0 = 0 from rfl, zero, add_zero, sub_zero, Nat.zero_mul, iterate_zero_apply]
    | succ i ih =>
      rw [step (i + 1), step i, add_sub_add_left_eq_sub, ← A.iter_sub]
      rw [← step i, ih, Nat.succ_mul, Nat.add_comm, iterate_add_apply]
  have cauchy (d : ℕ) : ∃ j, ∀ i ≥ j, ∀ k ≥ j, p i - p k ∈ A.U d := by
    obtain ⟨j, hj⟩ := hy.2 d
    have small (i : ℕ) (hi : j ≤ i) : p (i + 1) - p i ∈ A.U d := by
      rw [diff]
      exact hj _ (hi.trans (Nat.le_mul_of_pos_right i hq))
    refine ⟨j, fun i hi k hk => ?_⟩
    rw [← sub_sub_sub_cancel_right (p i) (p k) (p j)]
    exact (A.U d).sub_mem (A.increments p d j small i hi) (A.increments p d j small k hk)
  obtain ⟨x, hx⟩ := complete.lim p cauchy
  refine ⟨x, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply complete.sep
    intro d
    obtain ⟨j, hj⟩ := hx (max A.s d)
    apply A.anti (le_max_right A.s d)
    have e := A.deep (le_max_left A.s d) (hj j le_rfl) q
    rw [A.iter_sub] at e
    have h := (A.U _).sub_mem (hj (j + 1) (by omega)) e
    rw [step] at h
    convert h using 1
    abel
  · have hp (n i : ℕ) : A.T^[i] (p n) ∈ A.U c := by
      induction n generalizing i with
      | zero =>
        rw [show p 0 = 0 from rfl, zero]
        exact (A.U c).zero_mem
      | succ n ih =>
        rw [step, A.iter_add, ← iterate_add_apply]
        exact (A.U c).add_mem (hy.1 i) (ih _)
    intro i
    obtain ⟨j, hj⟩ := hx A.s
    have e := A.deep le_rfl (hj j le_rfl) i
    rw [A.iter_sub] at e
    exact ((A.U c).sub_mem_iff_left (hp j i)).mp (A.anti hc e)

end Filtration


namespace Block

variable {l : ℕ} (v : Fin (l + 1) → R)

/-- Integral unitriangular change of basis. -/
def shear : V R l →ₗ[R] V R l where
  toFun w := (w.1 + w.2 • v, w.2)
  map_add' w w' := by
    apply Prod.ext
    · change w.1 + w'.1 + (w.2 + w'.2) • v =
        w.1 + w.2 • v + (w'.1 + w'.2 • v)
      rw [add_smul]
      abel
    · rfl
  map_smul' a w := by
    apply Prod.ext
    · change a • w.1 + (a * w.2) • v = a • (w.1 + w.2 • v)
      rw [smul_add, mul_smul]
    · rfl

theorem shear_bijective : Bijective (shear v) := by
  have inv (w : V R l) : shear (-v) (shear v w) = w := by
    apply Prod.ext
    · change w.1 + w.2 • v + w.2 • (-v) = w.1
      rw [smul_neg, add_neg_cancel_right]
    · rfl
  have rev (w : V R l) : shear v (shear (-v) w) = w := by
    apply Prod.ext
    · change w.1 + w.2 • (-v) + w.2 • v = w.1
      rw [smul_neg, neg_add_cancel_right]
    · rfl
  exact ⟨LeftInverse.injective inv, RightInverse.surjective rev⟩

theorem shear_commutes (σ : R →+* R) (E z : R)
    (hv : ∀ i, E * v i = σ (v (prev i)) + if i = 0 then z else 0)
    (w : V R l) : shear v (F σ E 0 w) = F σ E z (shear v w) := by
  apply Prod.ext
  · funext i
    change (σ (w.1 (prev i)) + (if i = 0 then (0 : R) * σ w.2 else 0)) +
        E * σ w.2 * v i =
      σ (w.1 (prev i) + w.2 * v (prev i)) + if i = 0 then z * σ w.2 else 0
    rw [map_add, map_mul σ, mul_comm E, mul_assoc, hv]
    split <;> ring
  · rfl

variable {A : Filtration σ M} {E z : R} (D : Division A E) (c : ℕ) (hc : c ≤ A.s)

/-- Conversely an element of C gives an integral intertwiner of every
cyclic size, by summing the convergent orbit in residue classes. -/
theorem sufficient (complete : A.Complete) (hint : A.U c ≤ LinearMap.range D.inc)
    (hz : z ∈ D.C c hc) (l : ℕ) : Pass D c l z := by
  obtain ⟨x, hx, hx'⟩ := A.solve complete c hc (l + 1) (Nat.succ_pos _) hz
  choose v hv using fun i : Fin (l + 1) => hint (hx' i.val)
  have rel (i : Fin (l + 1)) :
      E * v i = σ (v (prev i)) + if i = 0 then z else 0 := by
    apply D.div_injective
    rw [D.cancel, hv, map_add, ← D.twist, hv]
    cases i using Fin.cases with
    | zero =>
      rw [if_pos rfl, add_comm (A.T _) _]
      change x = D.div z + A.T (A.T^[l] x)
      rwa [← iterate_succ_apply' A.T l x]
    | succ i =>
      rw [if_neg (Fin.succ_ne_zero i), map_zero, add_zero]
      exact iterate_succ_apply' A.T i.val x
  refine ⟨shear v, shear_bijective v, shear_commutes v σ E z rel, ?_⟩
  intro i
  change D.inc (((0 : Fin (l+1) → R) + (1 : R) • v) i) ∈ A.U c
  rw [one_smul, zero_add, hv]
  exact hx' _

/-- On a separated, complete filtered model with finite quotient, C is
the greatest ideal passing the single selected cyclic block test. -/
theorem greatest {Q : Type*} [Finite Q] (π : M → Q)
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s)
    (H : Separated σ E) (complete : A.Complete) (hint : A.U c ≤ LinearMap.range D.inc) :
    ∃ m : ℕ, IsGreatest {I : Ideal R | ∀ z ∈ I, Pass D c (m + (m + 1)) z} (D.C c hc) := by
  obtain ⟨m, hm⟩ := necessary H D c π hc hq
  exact ⟨m, fun _ hz => sufficient D c hc complete hint hz _, fun I hI => hm I hI⟩

end Block

/-- Arithmetic hypotheses needed for the staircase estimates. Write P for
the coefficient p in R. The relation for u^e follows from E = a u^e + P b₀
when a is a unit. No domain assumption on the coefficient ring is used. -/
structure Arithmetic {A : Filtration σ M} {E : R} (D : Division A E) where
  P : R
  u : R
  α : R
  β : R
  p : ℕ
  n : ℕ
  e : ℕ
  hp : 2 ≤ p
  nil : P ^ n = 0
  fixed : σ P = P
  frob : σ u = u ^ p
  relation : u ^ e = E * α + P * β
  levels : ∀ d x, x ∈ A.U d ↔ ∃ r, D.inc (u ^ d * r) = x

namespace Arithmetic

variable {A : Filtration σ M} {E : R} {D : Division A E} (B : Arithmetic D)

theorem split_layer (j k b : ℕ) (r : R) :
    B.P ^ j * B.u ^ ((k + 1) * B.e + b) * r =
      E * (B.P ^ j * B.u ^ (k * B.e + b) * (B.α * r)) +
      B.P ^ (j + 1) * B.u ^ (k * B.e + b) * (B.β * r) := by
  rw [show (k + 1) * B.e + b = k * B.e + b + B.e by rw [Nat.succ_mul]; omega,
    pow_add B.u, B.relation, pow_succ]
  ring

/-- Division by E lowers the layer index once. The remainder is divisible
by one additional P, so the induction stops at the nilpotence exponent. -/
theorem div_layers (b i d : ℕ)
    (h : ∀ j k, B.n ≤ j + (k + 1) → ∀ r : R,
      A.T^[i] (D.inc (B.P ^ j * B.u ^ (k * B.e + b) * r)) ∈ A.U d)
    (j k : ℕ) (hk : B.n ≤ j + k) (r : R) :
    A.T^[i] (D.div (B.P ^ j * B.u ^ (k * B.e + b) * r)) ∈ A.U d := by
  induction k generalizing j r with
  | zero =>
    rw [pow_eq_zero_of_le (show B.n ≤ j by omega) B.nil, zero_mul, zero_mul,
      map_zero, iterate_fixed (show A.T 0 = 0 by rw [map_zero])]
    exact (A.U d).zero_mem
  | succ k ih =>
    rw [B.split_layer, map_add, D.cancel, A.iter_add]
    exact (A.U d).add_mem (h j k hk _) (ih (j + 1) (by omega) _)

theorem grow (k b : ℕ) (hb : B.e < (B.p - 1) * b) :
    (k + 1) * B.e + (b + 1) ≤ B.p * (k * B.e + b) := by
  have h := Nat.le_mul_of_pos_left (k * B.e) (show 0 < B.p by have := B.hp; omega)
  rw [Nat.succ_mul, Nat.mul_add]
  rw [Nat.sub_one_mul] at hb
  omega

/-- Applying T to an integral layer gains one extra digit at each step,
with the remaining P-exponent charged only at division. -/
theorem iter_layer (i b : ℕ) (hb : B.e < (B.p - 1) * b)
    (j k : ℕ) (hk : B.n ≤ j + (k + 1)) (r : R) :
    A.T^[i] (D.inc (B.P ^ j * B.u ^ (k * B.e + b) * r)) ∈ A.U (b + i) := by
  induction i generalizing b j k r with
  | zero =>
    rw [iterate_zero_apply, Nat.add_zero]
    apply (B.levels _ _).mpr
    refine ⟨B.P ^ j * B.u ^ (k * B.e) * r, ?_⟩
    rw [pow_add]
    congr 1
    ring
  | succ i ih =>
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (B.grow k b hb)
    rw [iterate_succ_apply, D.twist, map_mul σ, map_mul σ, map_pow, map_pow,
      B.fixed, B.frob, ← pow_mul, ht, pow_add B.u _ t]
    rw [← mul_assoc, mul_assoc _ (B.u ^ t) (σ r),
      show b + i.succ = b + 1 + i by omega]
    apply B.div_layers _ _ _ _ j (k + 1) hk
    intro j' k' h' r'
    exact ih (b + 1) (lt_of_lt_of_le hb (Nat.mul_le_mul_left _ (Nat.le_succ _))) j' k' h' r'

theorem staircase_bound (i b : ℕ) (hb : B.e < (B.p - 1) * b)
    (j k : ℕ) (hk : B.n ≤ j + k) (r : R) :
    A.T^[i] (D.div (B.P ^ j * B.u ^ (k * B.e + b) * r)) ∈ A.U (b + i) :=
  B.div_layers b i _ (B.iter_layer i b hb) j k hk r

/-- I_b, using all allowed exponents k ≥ n - j. -/
def I (b : ℕ) : Ideal R :=
  Ideal.span {z | ∃ j k : ℕ, B.n ≤ j + k ∧ z = B.P ^ j * B.u ^ (k * B.e + b)}

/-- J_b = E B. The generator exponents m are characterized by two
inequalities instead of a ceiling division. -/
def J (b : ℕ) : Ideal R :=
  Ideal.span {z | ∃ j k m : ℕ, B.n ≤ j + k ∧ b ≤ m ∧ k * B.e + b ≤ B.p * m ∧
    z = E * (B.P ^ j * B.u ^ m)}

variable (b : ℕ) (hb : B.e < (B.p - 1) * b)

include hb in
theorem I_le_J : B.I b ≤ B.J b := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, k, hk, rfl⟩
  change B.P ^ j * B.u ^ (k * B.e + b) ∈ B.J b
  induction k generalizing j with
  | zero =>
    rw [pow_eq_zero_of_le (show B.n ≤ j by omega) B.nil, zero_mul]
    exact (B.J b).zero_mem
  | succ k ih =>
    have first : E * (B.P ^ j * B.u ^ (k * B.e + b)) ∈ B.J b :=
      Ideal.subset_span ⟨j, k + 1, k * B.e + b, hk, by omega,
        (show (k + 1) * B.e + b ≤ (k + 1) * B.e + (b + 1) by omega).trans
          (B.grow k b hb), rfl⟩
    have second := ih (j + 1) (by omega)
    rw [← mul_one (B.P ^ j * _), B.split_layer, mul_one, mul_one, ← mul_assoc E]
    exact (B.J b).add_mem ((B.J b).mul_mem_right _ first) ((B.J b).mul_mem_right _ second)

include hb in
theorem J_le_C (hs : b ≤ A.s) : B.J b ≤ D.C b hs := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, k, m, hk, hm, hp, rfl⟩
  change A.Good b (D.div (E * (B.P ^ j * B.u ^ m)))
  rw [D.cancel]
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hp
  have later (i : ℕ) :
      A.T^[i + 1] (D.inc (B.P ^ j * B.u ^ m)) ∈ A.U (b + i) := by
    rw [iterate_succ_apply, D.twist, map_mul σ, map_pow, map_pow, B.fixed, B.frob,
      ← pow_mul, ht, pow_add B.u _ t, ← mul_assoc]
    exact B.staircase_bound i b hb j k hk _
  constructor
  · rintro (_ | i)
    · apply A.anti hm
      rw [iterate_zero_apply, mul_comm]
      exact (B.levels _ _).mpr ⟨_, rfl⟩
    · exact A.anti (by omega : b ≤ b + i) (later i)
  · intro d
    refine ⟨d + 1, ?_⟩
    rintro (_ | i) hi
    · omega
    · exact A.anti (by omega : d ≤ b + i) (later i)

theorem precision_le_I :
    (A.U (B.n * B.e + b)).comap D.inc ≤ B.I b := by
  intro x hx
  obtain ⟨r, hr⟩ := (B.levels _ (D.inc x)).mp hx
  rw [← D.inj hr]
  apply Ideal.mul_mem_right
  exact Ideal.subset_span ⟨0, B.n, by omega, by rw [pow_zero, one_mul]⟩


/-- For any admissible c the divided orbit condition implies the one
at c = 0. -/
theorem C_le_C_zero (hs : b ≤ A.s) : D.C b hs ≤ D.C 0 (Nat.zero_le _) := by
  intro z hz
  change A.Good b (D.div z) at hz
  exact ⟨fun i => A.anti (Nat.zero_le b) (hz.1 i), hz.2⟩

section Constants

variable {W : Type*} [CommRing W] (ε : R →+* W) (τ : W →+* W)
  (hτ : Injective τ) (comm : ∀ x, ε (σ x) = τ (ε x)) (he : ε E = ε B.P)
  (ker : ∀ x, ε x = 0 → D.inc x ∈ A.U 1)

include B hτ comm he ker in
/-- Every integral forward orbit vanishes on the constant coefficient.
The only coefficient hypotheses used are injectivity of Frobenius,
compatibility of constant terms, and E(0) = P. -/
theorem constant_zero {y : M} (hy : ∀ i : ℕ, A.T^[i] y ∈ A.U 0) :
    ∀ i : ℕ, A.T^[i] y ∈ A.U 1 := by
  have int (i : ℕ) : ∃ r, D.inc r = A.T^[i] y := by
    obtain ⟨r, hr⟩ := (B.levels _ _).mp (hy i)
    exact ⟨_, hr⟩
  choose r hr using int
  have step (i : ℕ) : σ (r i) = E * r (i + 1) := by
    apply D.div_injective
    rw [← D.twist, D.cancel, hr, hr, iterate_succ_apply']
  have fix : τ (ε B.P) = ε B.P := by rw [← comm, B.fixed]
  have aux (i j : ℕ) : τ^[j] (ε (r i)) = (ε B.P) ^ j * ε (r (i + j)) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterate_succ_apply', ih, map_mul, map_pow, fix, ← comm, step,
        map_mul, he, pow_succ, mul_assoc, Nat.add_assoc]
  intro i
  rw [← hr]
  apply ker
  apply hτ.iterate B.n
  rw [aux, ← map_pow, B.nil, map_zero, zero_mul, iterate_fixed (show τ 0 = 0 by rw [map_zero])]

include B hτ comm he ker in
theorem C_zero_eq_C_one (hs : 1 ≤ A.s) :
    D.C 0 (Nat.zero_le _) = D.C 1 hs := by
  apply le_antisymm _ (C_le_C_zero 1 hs)
  intro z hz
  change A.Good 0 (D.div z) at hz
  exact ⟨B.constant_zero ε τ hτ comm he ker hz.1, hz.2⟩

end Constants

end Arithmetic

section Gain

variable (u P α β E : R) (n e : ℕ)

/-- This estimate is independent of the filtration assumptions. -/
theorem denominator_dvd (nil : P ^ n = 0) (rel : u ^ e = E * α + P * β) :
    E ∣ u ^ (n * e) := by
  have claim (k j : ℕ) (h : n ≤ j + k) : E ∣ P ^ j * u ^ (k * e) := by
    induction k generalizing j with
    | zero =>
      rw [pow_eq_zero_of_le (show n ≤ j by omega) nil, zero_mul]
      exact dvd_zero _
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (j + 1) (by omega)
      refine ⟨P ^ j * u ^ (k * e) * α + w * β, ?_⟩
      rw [Nat.succ_mul, pow_add, rel, mul_add E, ← mul_assoc E w, ← hw, pow_succ]
      ring
  simpa using claim n 0 (by omega)

/-- Filtration by the image of u^d R in M. -/
def powers (u : R) (inc : R →ₗ[R] M) (d : ℕ) : Submodule R M where
  carrier := {x | ∃ r, inc (u ^ d * r) = x}
  zero_mem' := ⟨0, by rw [mul_zero, map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨r, rfl⟩ ⟨s, rfl⟩
    exact ⟨r + s, by rw [mul_add, map_add]⟩
  smul_mem' := by
    rintro a _ ⟨r, rfl⟩
    exact ⟨a * r, by rw [mul_left_comm, ← smul_eq_mul, map_smul]⟩

theorem powers_anti (inc : R →ₗ[R] M) : Antitone (powers u inc) := by
  intro d d' hd x hx
  obtain ⟨r, rfl⟩ := hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact ⟨u ^ k * r, by rw [pow_add, mul_assoc]⟩

/-- A constructor proving the required gain at s = ne + b directly from
the Eisenstein relation, the σ-action on u, and p ≥ 2, b ≥ 1. -/
def ofEisenstein (p b : ℕ) (hp : 2 ≤ p) (hb : 0 < b)
    (nil : P ^ n = 0) (rel : u ^ e = E * α + P * β) (frob : σ u = u ^ p)
    (T : M →ₛₗ[σ] M) (inc div : R →ₗ[R] M)
    (cancel : ∀ x, div (E * x) = inc x) (twist : ∀ x, T (inc x) = div (σ x)) :
    Filtration σ M where
  T := T
  U := powers u inc
  anti := powers_anti u inc
  s := n * e + b
  gain := by
    intro d hd x hx
    obtain ⟨r, rfl⟩ := hx
    have hle : n * e + (d + 1) ≤ p * d := by
      have := Nat.mul_le_mul_right d hp
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨w, hw⟩ := denominator_dvd u P α β E n e nil rel
    refine ⟨w * u ^ t * σ r, ?_⟩
    rw [twist, map_mul σ, map_pow, frob, ← pow_mul, ht, pow_add u _ t, pow_add u (n * e), hw,
      ← cancel]
    congr 1
    ring

end Gain

namespace Arithmetic

variable {A : Filtration σ M} {E : R} {D : Division A E} (B : Arithmetic D)

/-- The powers of (P,u), presented by their monomials. -/
def maximalPower (d : ℕ) : Ideal R :=
  Ideal.span {x | ∃ j k : ℕ, d ≤ j + k ∧ x = B.P ^ j * B.u ^ k}

theorem maximal_step (hE : ∃ a, E = B.P + B.u * a) (d : ℕ) :
    ∀ x ∈ B.maximalPower d, E * σ x ∈ B.maximalPower (d + 1) := by
  let J := B.maximalPower (d + 1)
  let K : Ideal R := {
    carrier := {x | E * σ x ∈ J}
    zero_mem' := by
      change E * σ 0 ∈ J
      rw [map_zero, mul_zero]
      exact J.zero_mem
    add_mem' := by
      intro x y hx hy
      change E * σ (x + y) ∈ J
      rw [map_add, mul_add]
      exact J.add_mem hx hy
    smul_mem' := by
      intro a x hx
      change E * σ (a * x) ∈ J
      rw [map_mul, mul_left_comm]
      exact J.mul_mem_left _ hx }
  suffices B.maximalPower d ≤ K from fun _ hx => this hx
  apply Ideal.span_le.mpr
  rintro _ ⟨j, k, hk, rfl⟩
  obtain ⟨a, ha⟩ := hE
  change E * σ (B.P ^ j * B.u ^ k) ∈ J
  rw [congrArg (fun a => a * σ (B.P ^ j * B.u ^ k)) ha, map_mul, map_pow, map_pow, B.fixed, B.frob, ← pow_mul]
  have h := Nat.le_mul_of_pos_left k (show 0 < B.p by have := B.hp; omega)
  have h1 : B.P ^ (j + 1) * B.u ^ (B.p * k) ∈ J :=
    Ideal.subset_span ⟨j + 1, B.p * k, by omega, rfl⟩
  have h2 : B.P ^ j * B.u ^ (B.p * k + 1) ∈ J :=
    Ideal.subset_span ⟨j, B.p * k + 1, by omega, rfl⟩
  convert J.add_mem h1 (J.mul_mem_right a h2) using 1
  rw [pow_succ, pow_succ B.u]
  ring

theorem maximal_le (d : ℕ) :
    B.maximalPower (B.n + d) ≤ (A.U d).comap D.inc := by
  apply Ideal.span_le.mpr
  rintro _ ⟨j, k, hk, rfl⟩
  change D.inc (B.P ^ j * B.u ^ k) ∈ A.U d
  by_cases hj : B.n ≤ j
  · rw [pow_eq_zero_of_le hj B.nil, zero_mul, map_zero]
    exact (A.U d).zero_mem
  · apply A.anti (show d ≤ k by omega)
    rw [mul_comm]
    exact (B.levels _ _).mpr ⟨_, rfl⟩

/-- The lower-left block needs only separatedness of the u-filtration.
The second filtration used to kill this block is constructed here. -/
def separated (complete : A.Complete) (hE : ∃ a, E = B.P + B.u * a) :
    Block.Separated σ E where
  J := B.maximalPower
  base x := by
    have one : B.P ^ 0 * B.u ^ 0 ∈ B.maximalPower 0 :=
      Ideal.subset_span ⟨0, 0, by omega, rfl⟩
    simpa using (B.maximalPower 0).mul_mem_right x one
  step := B.maximal_step hE
  sep := by
    intro x hx
    apply D.inj
    rw [map_zero]
    exact complete.sep _ (fun d => B.maximal_le d (hx _))

/-- In the arithmetic model the one-block characterization follows from
the finite quotient, completeness and the constant term of E. -/
theorem cyclic_test {Q : Type*} [Finite Q] (π : M → Q)
    (c : ℕ) (hc : c ≤ A.s)
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s)
    (complete : A.Complete) (hE : ∃ a, E = B.P + B.u * a) :
    ∃ m : ℕ, IsGreatest {I : Ideal R | ∀ z ∈ I, Block.Pass D c (m + (m + 1)) z}
      (D.C c hc) := by
  apply Block.greatest D c hc π hq (B.separated complete hE) complete
  intro x hx
  obtain ⟨r, hr⟩ := (B.levels _ _).mp hx
  exact ⟨_, hr⟩

end Arithmetic

namespace Filtration

variable {Q k : Type*} [Finite Q] (A : Filtration σ M)
  (π : M → Q) (c : ℕ)
  (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s)
  (lift : k → R) (units : ∀ a b, a ≠ b → IsUnit (lift a - lift b))

/-- Number of residue classes of X recorded by the projection. -/
noncomputable def count (π : M → Q) (X : Submodule R M) : ℕ :=
  Nat.card ↥(π '' (X : Set M))

include hq units in
/-- One strict inclusion multiplies the number of residue classes by
at least the residue field size. Only unit differences of lifts are used. -/
theorem count_growth (X Y : Submodule R M) (hx : A.U A.s ≤ X)
    (hxy : X < Y) (hy : Y ≤ A.U c) : count π X * Nat.card k ≤ count π Y := by
  obtain ⟨y, hY, hX⟩ := SetLike.exists_of_lt hxy
  let S := π '' (X : Set M)
  let T := π '' (Y : Set M)
  have reps (a : S) : ∃ x ∈ X, π x = a.val := a.property
  choose r hr he using reps
  let t (a : S × k) := r a.1 + lift a.2 • y
  have ht (a : S × k) : t a ∈ Y :=
    Y.add_mem (hxy.le (hr a.1)) (Y.smul_mem _ hY)
  let f : S × k → T := fun a => ⟨π (t a), t a, ht a, rfl⟩
  have hf : Injective f := by
    intro a b hab
    have e : t a - t b ∈ A.U A.s :=
      (hq _ (hy (ht a)) _ (hy (ht b))).mp (congrArg Subtype.val hab)
    have scalar : a.2 = b.2 := by
      by_contra hn
      apply hX
      apply (X.smul_mem_iff_of_isUnit (units _ _ hn)).mp
      have hh := X.sub_mem (hx e) (X.sub_mem (hr a.1) (hr b.1))
      rw [sub_smul]
      convert hh using 1
      unfold t
      abel
    apply Prod.ext _ scalar
    apply Subtype.ext
    rw [← he, ← he]
    apply (hq _ (hy (hxy.le (hr _))) _ (hy (hxy.le (hr _)))).mpr
    unfold t at e
    rwa [scalar, add_sub_add_right_eq_sub] at e
  have hh := Nat.card_le_card_of_injective f hf
  rw [Nat.card_prod] at hh
  exact hh

include hq units in
theorem stabilize_by_count (hc : c ≤ A.s) (hn : 1 < Nat.card k) (h : ℕ)
    (bound : count π (A.U c) ≤ Nat.card k ^ h) :
    A.K c h = A.K c (h + 1) := by
  apply A.stabilize c hc (fun X => Nat.log (Nat.card k) (count π X))
  · intro X Y hx hxy hy
    haveI : Nonempty ↥(π '' (X : Set M)) := ⟨⟨π 0, 0, X.zero_mem, rfl⟩⟩
    have pos : 0 < count π X := Nat.card_pos
    have m := Nat.log_mono_right (b := Nat.card k)
      (A.count_growth π c hq lift units X Y hx hxy hy)
    rw [Nat.log_mul_base hn pos.ne'] at m
    exact m
  · intro X _ hx
    have included : π '' (X : Set M) ⊆ π '' (A.U c : Set M) := Set.image_mono hx
    have m : count π X ≤ count π (A.U c) :=
      Nat.card_le_card_of_injective _ (Set.inclusion_injective included)
    exact (Nat.log_mono_right (m.trans bound)).trans_eq (Nat.log_pow hn h)

include hq units in
/-- The shorter test using only the quotient size and a set of residue
representatives. There is no assumed chain bound in this formulation. -/
theorem short_test {E : R} (D : Division A E) (hc : c ≤ A.s)
    (hint : A.U c ≤ LinearMap.range D.inc) (hn : 1 < Nat.card k) (n : ℕ)
    (bound : count π (A.U c) ≤ Nat.card k ^ (n * (A.s - c))) (z : R) :
    z ∈ D.C c hc ↔ ∃ x, z = E * x ∧ D.inc x ∈ A.K c (n * (A.s - c)) := by
  have h := A.stabilize_by_count π c hq lift units hc hn _ bound
  exact D.C_eq_of_stable c hc h hint z

end Filtration

namespace Arithmetic

variable {A : Filtration σ M} {E : R} {D : Division A E} (B : Arithmetic D)
  {W : Type*} (digit : W → R) (expansion : ∀ x : R, ∃ w t, x = digit w + B.u * t)

include expansion in
/-- A finite collection of coefficient digits covers every interval of
the u-filtration. The digit expansion need not be unique. -/
theorem cover (d k : ℕ) : ∃ f : (Fin k → W) → M,
    ∀ x ∈ A.U d, ∃ a, x - f a ∈ A.U (d + k) := by
  induction k generalizing d with
  | zero =>
    refine ⟨fun _ => 0, fun x hx => ⟨Fin.elim0, ?_⟩⟩
    rwa [sub_zero]
  | succ k ih =>
    obtain ⟨f, hf⟩ := ih (d + 1)
    refine ⟨fun a => D.inc (B.u ^ d * digit (a 0)) + f (fun i => a i.succ), ?_⟩
    intro x hx
    obtain ⟨r, rfl⟩ := (B.levels _ _).mp hx
    obtain ⟨w, t, rfl⟩ := expansion r
    obtain ⟨a, ha⟩ := hf (D.inc (B.u ^ (d + 1) * t)) ((B.levels _ _).mpr ⟨_, rfl⟩)
    refine ⟨Fin.cons w a, ?_⟩
    simp only [Fin.cons_zero, Fin.cons_succ, mul_add, ← mul_assoc, ← pow_succ, map_add,
      add_sub_add_left_eq_sub]
    rwa [show d + k.succ = d + 1 + k by omega]

variable [Finite W]

include expansion in
/-- Build the finite projection from a digit cover. Its values are sets
of representatives, so no uniqueness of the digit expansion is required. -/
theorem projection (c : ℕ) (hc : c ≤ A.s) :
    ∃ π : M → Set (Fin (A.s - c) → W),
      (∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s) ∧
      Filtration.count π (A.U c) ≤ Nat.card W ^ (A.s - c) := by
  obtain ⟨f, hf⟩ := B.cover digit expansion c (A.s - c)
  rw [Nat.add_sub_of_le hc] at hf
  let π (x : M) := {a | x - f a ∈ A.U A.s}
  have eq (x y : M) (h : x - y ∈ A.U A.s) : π x = π y := by
    apply Set.ext
    intro a
    change x - f a ∈ A.U A.s ↔ y - f a ∈ A.U A.s
    constructor
    · intro hx
      simpa only [sub_sub_sub_cancel_left] using (A.U A.s).sub_mem hx h
    · intro hy
      simpa only [sub_add_sub_cancel] using (A.U A.s).add_mem h hy
  refine ⟨π, ?_, ?_⟩
  · intro x hx y _
    refine ⟨fun he => ?_, eq x y⟩
    obtain ⟨a, ha⟩ := hf x hx
    have hb : a ∈ π y := he ▸ (show a ∈ π x from ha)
    simpa only [sub_sub_sub_cancel_right] using
      (A.U A.s).sub_mem ha (show y - f a ∈ A.U A.s from hb)
  · let S := π '' (A.U c : Set M)
    have reps (q : S) : ∃ a, π (f a) = q.val := by
      obtain ⟨x, hx, he⟩ := q.property
      obtain ⟨a, ha⟩ := hf x hx
      exact ⟨a, (eq x _ ha).symm.trans he⟩
    choose g hg using reps
    have inj : Injective g := by
      intro a b hab
      apply Subtype.ext
      rw [← hg, ← hg, hab]
    have h := Nat.card_le_card_of_injective g inj
    rw [Nat.card_fun, Nat.card_fin] at h
    exact h

include expansion in
/-- Arithmetic form of both finite tests. Assumptions on the digits are
existence of expansions, the coefficient cardinality, and unit differences
between distinct residue lifts. -/
theorem two_tests {k : Type*} (lift : k → R)
    (units : ∀ a b, a ≠ b → IsUnit (lift a - lift b))
    (hn : 1 < Nat.card k) (hw : Nat.card W = Nat.card k ^ B.n)
    (c : ℕ) (hc : c ≤ A.s) (complete : A.Complete) (hE : ∃ a, E = B.P + B.u * a) :
    (∃ m : ℕ, IsGreatest {I : Ideal R | ∀ z ∈ I, Block.Pass D c (m + (m + 1)) z}
      (D.C c hc)) ∧
    (∀ z, z ∈ D.C c hc ↔ ∃ x, z = E * x ∧ D.inc x ∈ A.K c (B.n * (A.s - c))) := by
  obtain ⟨π, hπ, hcard⟩ := B.projection digit expansion c hc
  rw [hw, ← pow_mul] at hcard
  refine ⟨B.cyclic_test π c hc hπ complete hE, ?_⟩
  apply A.short_test π c hπ lift units D hc _ hn B.n hcard
  intro x hx
  obtain ⟨r, hr⟩ := (B.levels _ _).mp hx
  exact ⟨_, hr⟩

end Arithmetic

namespace Block

variable {l : ℕ}

/-- The permutation used in the linearized block. -/
noncomputable def rotate (l : ℕ) : Equiv.Perm (Fin (l + 1)) :=
  Equiv.ofBijective prev ⟨prev_injective, Finite.surjective_of_injective prev_injective⟩

variable (E z : R)

/-- The upper triangular linearized Frobenius. -/
def phi : V R l →ₗ[R] V R l where
  toFun w := (fun i => w.1 (prev i) + if i = 0 then z * w.2 else 0, E * w.2)
  map_add' w w' := by
    apply Prod.ext
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      split <;> ring
    · exact mul_add E w.2 w'.2
  map_smul' a w := by
    apply Prod.ext
    · funext i
      change a * w.1 (prev i) + (if i = 0 then z * (a * w.2) else 0) =
        a * (w.1 (prev i) + if i = 0 then z * w.2 else 0)
      split <;> ring
    · exact mul_left_comm E a w.2

/-- Integral companion of the linearized block. -/
noncomputable def psi : V R l →ₗ[R] V R l where
  toFun w := (fun i => E * w.1 ((rotate l).symm i) -
    if (rotate l).symm i = 0 then z * w.2 else 0, w.2)
  map_add' w w' := by
    apply Prod.ext
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
      split <;> ring
    · rfl
  map_smul' a w := by
    apply Prod.ext
    · funext i
      change E * (a * w.1 ((rotate l).symm i)) -
          (if (rotate l).symm i = 0 then z * (a * w.2) else 0) =
        a * (E * w.1 ((rotate l).symm i) -
          if (rotate l).symm i = 0 then z * w.2 else 0)
      split <;> ring
    · rfl

theorem phi_psi (w : V R l) : phi E z (psi E z w) = E • w := by
  apply Prod.ext
  · funext i
    change E * w.1 ((rotate l).symm (rotate l i)) -
      (if (rotate l).symm (rotate l i) = 0 then z * w.2 else 0) +
      (if i = 0 then z * w.2 else 0) = E * w.1 i
    rw [Equiv.symm_apply_apply, sub_add_cancel]
  · rfl

theorem psi_phi (w : V R l) : psi E z (phi E z w) = E • w := by
  apply Prod.ext
  · funext i
    change E * (w.1 (rotate l ((rotate l).symm i)) +
        (if (rotate l).symm i = 0 then z * w.2 else 0)) -
      (if (rotate l).symm i = 0 then z * (E * w.2) else 0) = E * w.1 i
    rw [Equiv.apply_symm_apply]
    split <;> ring
  · rfl

theorem frobenius (σ : R →+* R) (w : V R l) :
    F σ E z w = phi E z (σ ∘ w.1, σ w.2) := rfl

/-- The identity identifies the reductions whenever the parameter is in I. -/
theorem reduced (σ : R →+* R) (I : Ideal R) (hz : z ∈ I) (w : V R l) :
    (∀ i, (F σ E z w).1 i - (F σ E 0 w).1 i ∈ I) ∧
    (F σ E z w).2 = (F σ E 0 w).2 := by
  refine ⟨fun i => ?_, rfl⟩
  simp only [F, add_sub_add_left_eq_sub, zero_mul, ite_self, sub_zero]
  split
  · exact I.mul_mem_right _ hz
  · exact I.zero_mem

/-- For a single selected block size the following tests are equivalent
pointwise in z. The prefix has m terms in U c and its next term lies in U s. -/
theorem exact_test {A : Filtration σ M} (D : Division A E)
    {Q : Type*} [Finite Q] (π : M → Q) (c : ℕ) (hc : c ≤ A.s)
    (hq : ∀ x ∈ A.U c, ∀ y ∈ A.U c, π x = π y ↔ x - y ∈ A.U A.s)
    (H : Separated σ E) (complete : A.Complete) (hint : A.U c ≤ LinearMap.range D.inc) :
    ∃ m : ℕ, ∀ t : R,
      (Pass D c (m + (m + 1)) t ↔ t ∈ D.C c hc) ∧
      (t ∈ D.C c hc ↔ (∀ i < m, A.T^[i] (D.div t) ∈ A.U c) ∧
        A.T^[m] (D.div t) ∈ A.U A.s) := by
  obtain ⟨P, hp⟩ := A.projected c π hq
  obtain ⟨m, hm⟩ := period P
  refine ⟨m, fun t => ?_⟩
  have first : Pass D c (m + (m + 1)) t → D.div t ∈ A.K c m := by
    rintro ⟨f, hb, hf, hi⟩
    exact A.cycle_prefix c π hq P hp m hm hc (column_cycle H f hf D hb.2 c m rfl hi)
  have second : D.div t ∈ A.K c m → t ∈ D.C c hc :=
    fun h => (A.good_iff_exists c hc _).mpr ⟨m, h⟩
  have third : t ∈ D.C c hc → Pass D c (m + (m + 1)) t :=
    fun h => sufficient D c hc complete hint h _
  rw [← A.mem_K c m]
  exact ⟨⟨second ∘ first, third⟩, ⟨first ∘ third, second⟩⟩

end Block
end Depth18
