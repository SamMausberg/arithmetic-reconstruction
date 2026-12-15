import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.RingTheory.Ideal.Operations

/-!
# Frobenius closure at fixed valuation and the blowup tower

The results here are intrinsic to modules. No finite flat group classification,
finite generation or regularity of the parameter is needed. The comparison to a
geometric blowup is an additional input when applying this file to group schemes.
-/

namespace IntegralKernel

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Ordinary stability of a submodule under an operator. -/
def Stable (F : M → M) (A : Submodule R M) : Prop :=
  ∀ x ∈ A, F x ∈ A

/-- Stability after dividing by any power of the parameter. -/
def Closed (u : R) (F : M → M) (T : Submodule R M) : Prop :=
  ∀ (j : ℕ) (x : M), u ^ j • x ∈ T → u ^ j • F x ∈ T

/-- The smallest enlargement obeying the fixed-valuation rule. -/
def close (u : R) (F : M → M) (A : Submodule R M) : Submodule R M :=
  sInf {T | A ≤ T ∧ Closed u F T}

theorem le_close (u : R) (F : M → M) (A : Submodule R M) :
    A ≤ close u F A := by
  intro x hx
  exact Submodule.mem_sInf.mpr fun _ h => h.1 hx

theorem closed_close (u : R) (F : M → M) (A : Submodule R M) :
    Closed u F (close u F A) := by
  intro j x hx
  exact Submodule.mem_sInf.mpr fun T h =>
    h.2 j x (Submodule.mem_sInf.mp hx T h)

theorem close_le {u : R} {F : M → M} {A T : Submodule R M}
    (i : A ≤ T) (h : Closed u F T) : close u F A ≤ T :=
  sInf_le (s := {T | A ≤ T ∧ Closed u F T}) ⟨i, h⟩

theorem close_eq_self {u : R} {F : M → M} {T : Submodule R M}
    (h : Closed u F T) : close u F T = T :=
  le_antisymm (close_le le_rfl h) (le_close u F T)

theorem close_mono (u : R) (F : M → M) {A B : Submodule R M} (h : A ≤ B) :
    close u F A ≤ close u F B :=
  close_le (h.trans (le_close u F B)) (closed_close u F B)

/-- The module quotient by an element, computed inside the ambient module. -/
def divide (r : R) (A : Submodule R M) : Submodule R M :=
  A.comap (LinearMap.lsmul R M r)

theorem mem_divide {r : R} {A : Submodule R M} {x : M} :
    x ∈ divide r A ↔ r • x ∈ A := Iff.rfl

theorem stable_divide {u : R} {F : M → M} {T : Submodule R M}
    (h : Closed u F T) (j : ℕ) : Stable F (divide (u ^ j) T) :=
  fun x hx => h j x hx

/-- One step. Adjoin the quotient by u and then enforce ordinary stability. -/
def blowup (u : R) (F : M → M) (A : Submodule R M) : Submodule R M :=
  sInf {T | divide u A ≤ T ∧ Stable F T}

theorem divided_le_blowup (u : R) (F : M → M) (A : Submodule R M) :
    divide u A ≤ blowup u F A := by
  intro x hx
  exact Submodule.mem_sInf.mpr fun _ h => h.1 hx

theorem stable_blowup (u : R) (F : M → M) (A : Submodule R M) :
    Stable F (blowup u F A) := by
  intro x hx
  exact Submodule.mem_sInf.mpr fun T h => h.2 x (Submodule.mem_sInf.mp hx T h)

theorem blowup_le {u : R} {F : M → M} {A T : Submodule R M}
    (i : divide u A ≤ T) (h : Stable F T) : blowup u F A ≤ T :=
  sInf_le (s := {T | divide u A ≤ T ∧ Stable F T}) ⟨i, h⟩

/-- Successive blowups inside the ambient module. -/
def tower (u : R) (F : M → M) (A : Submodule R M) : ℕ → Submodule R M
  | 0 => A
  | j + 1 => blowup u F (tower u F A j)

theorem tower_stable {F : M → M} {A : Submodule R M}
    (u : R) (hA : Stable F A) (j : ℕ) : Stable F (tower u F A j) := by
  cases j with
  | zero => exact hA
  | succ j => exact stable_blowup u F (tower u F A j)

theorem tower_le_divide {u : R} {F : M → M} {A T : Submodule R M}
    (hAT : A ≤ T) (hT : Closed u F T) (j : ℕ) :
    tower u F A j ≤ divide (u ^ j) T := by
  induction j with
  | zero =>
      intro x hx
      exact mem_divide.mpr (by simpa only [pow_zero, one_smul] using hAT hx)
  | succ j ih =>
      apply blowup_le _ (stable_divide hT (j+1))
      intro x hx
      rw [mem_divide, pow_succ, mul_smul]
      exact mem_divide.mp (ih (mem_divide.mp hx))

/-- The sum of all later stages after weighting the stage at distance i by u^i. -/
def series (u : R) (F : M → M) (A : Submodule R M) (j : ℕ) : Submodule R M :=
  ⨆ i : ℕ, (tower u F A (j+i)).map (LinearMap.lsmul R M (u ^ i))

theorem in_series {u : R} {F : M → M} {A : Submodule R M} {j i : ℕ}
    {x : M} (hx : x ∈ tower u F A (j+i)) : u^i • x ∈ series u F A j :=
  Submodule.mem_iSup_of_mem i (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem tower_le_series (u : R) (F : M → M) (A : Submodule R M) (j : ℕ) :
    tower u F A j ≤ series u F A j := by
  intro x hx
  simpa only [pow_zero,one_smul] using in_series (i := 0) (j := j) hx

theorem series_step (u : R) (F : M → M) (A : Submodule R M) (j : ℕ) :
    series u F A j = tower u F A j ⊔
      (series u F A (j+1)).map (LinearMap.lsmul R M u) := by
  apply le_antisymm
  · apply iSup_le
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    rw [LinearMap.lsmul_apply]
    cases i with
    | zero =>
        rw [pow_zero,one_smul]
        exact Submodule.mem_sup_left hx
    | succ i =>
        rw [pow_succ',mul_smul]
        apply Submodule.mem_sup_right
        apply Submodule.mem_map.mpr
        exact ⟨_,in_series (j := j+1) (i := i) (by
          simpa only [Nat.succ_add,Nat.add_succ] using hx),rfl⟩
  · apply sup_le (tower_le_series u F A j)
    rw [series, Submodule.map_iSup]
    apply iSup_le
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hx
    rw [LinearMap.lsmul_apply,LinearMap.lsmul_apply,← mul_smul,← pow_succ']
    exact in_series (j := j) (i := i+1) (by
      simpa only [Nat.succ_add,Nat.add_succ] using hy)

/-- Division commutes with removing the initial stage. -/
theorem series_divide_one {u : R} {F : M → M} {A : Submodule R M} {j : ℕ}
    {x : M} : u • x ∈ series u F A j ↔ x ∈ series u F A (j+1) := by
  rw [series_step u F A j]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,eq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hw
    rw [LinearMap.lsmul_apply] at eq
    have hxy : x-y ∈ tower u F A (j+1) := by
      apply divided_le_blowup
      rw [mem_divide, smul_sub, ← eq, add_sub_cancel_right]
      exact hz
    simpa only [sub_add_cancel] using
      (series u F A (j+1)).add_mem (tower_le_series u F A _ hxy) hy
  · intro hx
    exact Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)

theorem series_divide {u : R} {F : M → M} {A : Submodule R M}
    (j : ℕ) (x : M) :
    u^j • x ∈ series u F A 0 ↔ x ∈ series u F A j := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
      rw [pow_succ,mul_smul, ih, series_divide_one]

variable {σ : R →+* R} {φ : M →ₛₗ[σ] M} {A : Submodule R M} {u : R}

/-- This only requires σ(u) divisible by u, and works with torsion modules. -/
theorem series_stable (hu : u ∣ σ u) (hA : Stable φ A) (j : ℕ) :
    Stable φ (series u φ A j) := by
  intro x hx
  refine Submodule.iSup_induction _ (motive := fun z => φ z ∈ series u φ A j) hx ?_ ?_ ?_
  · intro i z hz
    obtain ⟨y,hy,rfl⟩ := Submodule.mem_map.mp hz
    obtain ⟨r,hr⟩ := hu
    rw [LinearMap.lsmul_apply, φ.map_smulₛₗ, map_pow,hr,mul_pow,mul_smul]
    exact in_series (i := i) (j := j) ((tower u φ A (j+i)).smul_mem _
        (tower_stable u hA _ _ hy))
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- The blowup tower generates precisely the least fixed-valuation closure. -/
theorem close_eq_series (hu : u ∣ σ u) (hA : Stable φ A) :
    close u φ A = series u φ A 0 := by
  apply le_antisymm
  · apply close_le (tower_le_series u φ A 0)
    intro j x hx
    exact (series_divide j _).mpr (series_stable hu hA j x ((series_divide j x).mp hx))
  · apply iSup_le
    intro i z hz
    obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
    rw [Nat.zero_add] at hx
    exact mem_divide.mp (tower_le_divide (le_close u φ A) (closed_close u φ A) i hx)

/-- The exact relation at every cut, with the tail terms retained. -/
theorem divide_close (hu : u ∣ σ u) (hA : Stable φ A) (j : ℕ) :
    divide (u^j) (close u φ A) = series u φ A j := by
  rw [close_eq_series hu hA]
  exact Submodule.ext (series_divide j)

/-- Write u^j M as a submodule of M. -/
def powerPart (M : Type*) [AddCommGroup M] [Module R M] (u : R) (j : ℕ) :
    Submodule R M := LinearMap.range (LinearMap.lsmul R M (u ^ j))

theorem mem_powerPart {j : ℕ} {x : M} :
    x ∈ powerPart M u j ↔ ∃ y : M, u ^ j • y = x := Iff.rfl

/-- The center and the closure have the same image at the residue level. -/
theorem residue_eq (hu : u ∣ σ u) (hA : Stable φ A) (j : ℕ) :
    divide (u^j) (close u φ A) ⊔ powerPart M u 1 =
    tower u φ A j ⊔ powerPart M u 1 := by
  rw [divide_close hu hA j, series_step]
  apply le_antisymm
  · refine sup_le (sup_le le_sup_left ?_) le_sup_right
    intro z hz
    obtain ⟨x,_,rfl⟩ := Submodule.mem_map.mp hz
    exact Submodule.mem_sup_right (mem_powerPart.mpr ⟨x,by
      rw [pow_one,LinearMap.lsmul_apply]⟩)
  · exact sup_le_sup_right (le_sup_left) _

/-- Its range represents u^j(M/T) divided by u^(j+1)(M/T). -/
def layerMap (u : R) (T : Submodule R M) (j : ℕ) :=
  (T ⊔ powerPart M u (j+1)).mkQ.comp (LinearMap.lsmul R M (u^j))

theorem layer_ker (u : R) (T : Submodule R M) (j : ℕ) :
    LinearMap.ker (layerMap u T j) = divide (u^j) T ⊔ powerPart M u 1 := by
  ext x
  rw [LinearMap.mem_ker,layerMap,LinearMap.comp_apply,LinearMap.lsmul_apply,
      Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    obtain ⟨z,hz,w,hw,eq⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := mem_powerPart.mp hw
    refine Submodule.mem_sup.mpr ⟨x - u • y,?_,u • y,?_,sub_add_cancel _ _⟩
    · rw [mem_divide,smul_sub,← mul_smul, ← pow_succ, ← eq,add_sub_cancel_right]
      exact hz
    · exact mem_powerPart.mpr ⟨y, by rw [pow_one]⟩
  · intro hx
    obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨y,rfl⟩ := mem_powerPart.mp hw
    rw [pow_one,smul_add,← mul_smul, ← pow_succ]
    exact Submodule.mem_sup.mpr ⟨_,mem_divide.mp hz,_,mem_powerPart.mpr ⟨y,rfl⟩,rfl⟩

/-- Every module layer is exactly the quotient by the corresponding center. -/
noncomputable def centerLayerEquiv (hu : u ∣ σ u) (hA : Stable φ A) (j : ℕ) :
    (M ⧸ (tower u φ A j ⊔ powerPart M u 1)) ≃ₗ[R]
      LinearMap.range (layerMap u (close u φ A) j) :=
  (Submodule.quotEquivOfEq _ _ ((layer_ker u (close u φ A) j).trans
    (residue_eq hu hA j)).symm).trans (LinearMap.quotKerEquivRange _)

section Primitive

variable {B : Type*} [CommRing B] [Algebra R B]

/-- In a primitive presentation the enlarged set of generators gives the same
ideal. The proof uses no assumptions on normal forms or a basis. -/
theorem primitive_ideal_eq (u : R) (F : M → M) (A : Submodule R M)
    (g : M →ₗ[R] B) (p : ℕ) (hp : 0 < p) (hf : ∀ x, g (F x) = (g x)^p) :
    Ideal.span (g '' (close u F A : Set M)) = Ideal.span (g '' (A : Set M)) := by
  let I := Ideal.span (g '' (A : Set M))
  let T : Submodule R M := {
    carrier := {x | g x ∈ I}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change g (x+y) ∈ I
      rw [map_add]
      exact I.add_mem hx hy
    smul_mem' := by
      intro r x hx
      change g (r • x) ∈ I
      rw [map_smul, Algebra.smul_def]
      exact I.mul_mem_left _ hx }
  have hAT : A ≤ T := fun x hx => Ideal.subset_span ⟨x,hx,rfl⟩
  have hT : Closed u F T := by
    intro j x hx
    change g (u^j • x) ∈ I at hx
    change g (u^j • F x) ∈ I
    rw [map_smul, hf, Algebra.smul_def]
    rw [map_smul,Algebra.smul_def] at hx
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [pow_succ', ← mul_assoc]
    exact Ideal.mul_mem_right _ _ hx
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact close_le hAT hT hx
  · exact Ideal.span_mono (Set.image_mono (show (A : Set M) ⊆ close u F A from
      fun _ hx => le_close u F A hx))

end Primitive

end IntegralKernel
