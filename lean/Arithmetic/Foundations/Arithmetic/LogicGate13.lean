import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# From a Boolean operation to multiplication

Work on the quotient by periods. A minimal direction is a nonzero vector
whose set of colour changes is minimal for inclusion. The proof uses
induction on its size both to span the space and to detect a non-affine
plane. The two axes of this plane support Boolean variables and translated
tests of the original operation suffice to check their product.
-/

namespace LogicGate
open Finset
open scoped Classical
noncomputable section

local notation "𝔽" => ZMod 2

variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

theorem twice (x : V) : x + x = 0 := by
  simpa [add_smul] using congrArg (· • x) (show (1 : 𝔽) + 1 = 0 by decide)

theorem cancel_twice (x u : V) : x + u + u = x := by rw [add_assoc, twice, add_zero]

theorem swap_cancel (x u v : V) : x + u + v + u = x + v := by
  rw [add_right_comm (x + u), cancel_twice]

def Aperiodic (g : V → 𝔽) : Prop := ∀ u, (∀ z, g (z + u) = g z) → u = 0

def Affine (g : V → 𝔽) : Prop := ∃ L : V →ₗ[𝔽] 𝔽, ∃ a, ∀ x, g x = L x + a

/-- The periods of a colouring form a binary subspace. -/
def periods (g : V → 𝔽) : Submodule 𝔽 V where
  carrier := {u | ∀ z, g (z + u) = g z}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv z
    rw [← add_assoc, hv, hu]
  smul_mem' := by
    intro c u hu
    rcases (by decide : ∀ b : 𝔽, b = 0 ∨ b = 1) c with rfl | rfl
    · intro z
      rw [zero_smul, add_zero]
    · rw [one_smul]
      exact hu

/-- The colouring descends to the quotient without periods. -/
def reduced (g : V → 𝔽) : (V ⧸ periods g) → 𝔽 :=
  Quotient.lift g fun x y h => by
    have p : x - y ∈ periods g := (Submodule.Quotient.eq _).mp (Quotient.sound h)
    simpa only [add_sub_cancel] using p y

@[simp] theorem reduced_apply (g : V → 𝔽) (x : V) :
    reduced g ((periods g).mkQ x) = g x := rfl

theorem reduced_aperiodic (g : V → 𝔽) : Aperiodic (reduced g) := by
  intro u hu
  obtain ⟨x, rfl⟩ := (periods g).mkQ_surjective u
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  intro y
  simpa only [← map_add, reduced_apply] using hu ((periods g).mkQ y)

theorem reduced_affine_iff (g : V → 𝔽) : Affine (reduced g) ↔ Affine g := by
  constructor
  · rintro ⟨L, a, ha⟩
    exact ⟨L.comp (periods g).mkQ, a, fun x => ha ((periods g).mkQ x)⟩
  · rintro ⟨L, a, ha⟩
    have kills : periods g ≤ LinearMap.ker L := by
      intro x hx
      have eq := hx 0
      simpa only [zero_add, ha, map_zero, add_eq_right] using eq
    refine ⟨(periods g).liftQ L kills, a, ?_⟩
    intro z
    obtain ⟨x, rfl⟩ := (periods g).mkQ_surjective z
    exact ha x

variable [Fintype V]

def changes (g : V → 𝔽) (u : V) : Finset V :=
  univ.filter fun z => g (z + u) ≠ g z

def MinimalDir (g : V → 𝔽) (u : V) : Prop :=
  u ≠ 0 ∧ ∀ v, v ≠ 0 → ¬ changes g v ⊂ changes g u

variable {g : V → 𝔽} {u v z : V}

omit [Module 𝔽 V] in
@[simp] theorem mem_changes : z ∈ changes g u ↔ g (z + u) ≠ g z := by
  simp [changes]

omit [Module 𝔽 V] in
theorem changes_nonempty (hg : Aperiodic g) (hu : u ≠ 0) :
    (changes g u).Nonempty := by
  by_contra h
  exact hu (hg u fun z => by_contra fun ne => h ⟨z, mem_changes.mpr ne⟩)

theorem changes_injective (hg : Aperiodic g) : Function.Injective (changes g) := by
  intro u v h
  have same (z : V) : g (z + u) = g (z + v) := by
    have binary : ∀ a b c : 𝔽, (a ≠ c ↔ b ≠ c) → a = b := by decide
    apply binary _ _ (g z)
    rw [← mem_changes, ← mem_changes, h]
  have zero : u + v = 0 := hg _ fun z => by
    rw [← add_assoc, ← same, cancel_twice]
  calc
    u = u + v + v := (cancel_twice u v).symm
    _ = v := by rw [zero, zero_add]

/-- Inclusion of supports on a four-point orbit forces both invariance of
the smaller support and cancellation on exactly that support. -/
private theorem square : ∀ a b c d : 𝔽,
    (c ≠ a → b ≠ a) → (a ≠ c → d ≠ c) →
    (d ≠ b → a ≠ b) → (b ≠ d → c ≠ d) →
    (d ≠ b ↔ c ≠ a) ∧ (d ≠ a ↔ b ≠ a ∧ ¬ c ≠ a) := by decide

theorem change_square (h : changes g v ⊆ changes g u) (z : V) :
    (z + u ∈ changes g v ↔ z ∈ changes g v) ∧
    (z ∈ changes g (u + v) ↔ z ∈ changes g u \ changes g v) := by
  have h' (x : V) : g (x + v) ≠ g x → g (x + u) ≠ g x :=
    fun hx => mem_changes.mp (h (mem_changes.mpr hx))
  simp only [mem_sdiff, mem_changes, ← add_assoc]
  apply square _ _ _ _ (h' z)
  · simpa only [cancel_twice, add_right_comm z v u] using h' (z + v)
  · simpa only [cancel_twice] using h' (z + u)
  · simpa only [cancel_twice, swap_cancel] using h' (z + u + v)

theorem changes_split (h : changes g v ⊆ changes g u) :
    changes g (u + v) = changes g u \ changes g v := by
  ext z
  exact (change_square h z).2

/-- Use any property stable under addition. In the induction step, both
summands of the direction have strictly smaller change sets. -/
theorem minimal_induction (hg : Aperiodic g) (P : V → Prop) (zero : P 0)
    (atom : ∀ x, MinimalDir g x → P x)
    (add : ∀ x y, P x → P y → P (x + y)) (u : V) : P u := by
  generalize hd : (changes g u).card = n
  induction n using Nat.strong_induction_on generalizing u with
  | h n ih =>
    by_cases hu : u = 0
    · exact hu.symm ▸ zero
    by_cases ha : MinimalDir g u
    · exact atom u ha
    obtain ⟨v, hv, hsub⟩ : ∃ v, v ≠ 0 ∧ changes g v ⊂ changes g u := by
      by_contra! h
      exact ha ⟨hu, h⟩
    have hs : changes g (u + v) ⊂ changes g u := by
      rw [changes_split hsub.1]
      exact sdiff_ssubset hsub.1 (changes_nonempty hg hv)
    have pv := ih _ ((card_lt_card hsub).trans_eq hd) v rfl
    have ps := ih _ ((card_lt_card hs).trans_eq hd) (u + v) rfl
    simpa only [cancel_twice] using add _ _ ps pv

theorem minimal_span (hg : Aperiodic g) :
    Submodule.span 𝔽 {u | MinimalDir g u} = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  let S := Submodule.span 𝔽 {u | MinimalDir g u}
  exact minimal_induction hg (· ∈ S) S.zero_mem (fun _ h => Submodule.subset_span h)
    fun _ _ => S.add_mem

/-- The tests at unchanged points of a minimal direction cut out
precisely the two values on the corresponding line. -/
theorem restrict_line (hg : Aperiodic g) (hu : MinimalDir g u) (x : V) :
    (∀ z ∉ changes g u, g (z + x) = g z) ↔ x = 0 ∨ x = u := by
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl hx
    right
    have sub : changes g x ⊆ changes g u := by
      intro z hz
      by_contra nz
      exact mem_changes.mp hz (h z nz)
    apply changes_injective hg
    by_contra ne
    exact hu.2 x hx (Finset.ssubset_iff_subset_ne.mpr ⟨sub, ne⟩)
  · rintro (rfl | rfl) z hz
    · rw [add_zero]
    · exact by_contra fun ne => hz (mem_changes.mpr ne)

/-- Vanishing mixed differences on all translates of pairs of minimal
directions implies affineness. No basis needs to be chosen. -/
theorem affine_of_flat (hg : Aperiodic g)
    (flat : ∀ u v, MinimalDir g u → MinimalDir g v → ∀ z,
      g (z + u + v) - g (z + v) = g (z + u) - g z) :
    Affine g := by
  let D (u z : V) := g (z + u) - g z
  have invariant (u : V) (hu : MinimalDir g u) (v : V) (z : V) :
      D u (z + v) = D u z := by
    revert z
    refine minimal_induction hg (fun v => ∀ z, D u (z + v) = D u z) ?_ ?_ ?_ v
    · simp
    · intro v hv z
      unfold D
      rw [add_right_comm z v u]
      exact flat u v hu hv z
    · intro v w hv hw z
      rw [← add_assoc, hw, hv]
  have constant (u z : V) : D u z = D u 0 := by
    revert z
    refine minimal_induction hg (fun u => ∀ z, D u z = D u 0) ?_ ?_ ?_ u
    · simp [D]
    · intro v hv z
      simpa only [zero_add] using invariant v hv z 0
    · intro v w hv hw z
      have telescope (x : V) : D (v + w) x = D w (x + v) + D v x := by
        unfold D
        rw [← add_assoc, sub_add_sub_cancel]
      rw [telescope, telescope, hw (z + v), hw (0 + v), hv z]
  let L : V →ₗ[𝔽] 𝔽 :=
    { toFun := fun x => g x - g 0
      map_add' := by
        intro x y
        have eq := constant y x
        unfold D at eq
        rw [zero_add] at eq
        rw [add_comm (g x - g 0), ← eq, sub_add_sub_cancel]
      map_smul' := by
        intro b x
        have binary : ∀ c : 𝔽, c = 0 ∨ c = 1 := by decide
        rcases binary b with rfl | rfl <;> simp }
  exact ⟨L, g 0, fun x => (sub_add_cancel (g x) (g 0)).symm⟩

/-- A nonzero mixed difference makes precisely one corner exceptional. -/
private theorem odd_square : ∀ a b c d : 𝔽, d - c ≠ b - a →
    (a ≠ b ∧ c = b ∧ d = b) ∨ (b ≠ a ∧ d = a ∧ c = a) ∨
    (c ≠ d ∧ a = d ∧ b = d) ∨ (d ≠ c ∧ b = c ∧ a = c) := by decide

theorem exceptional_plane (hg : Aperiodic g) (hna : ¬ Affine g) :
    ∃ u v w : V, MinimalDir g u ∧ MinimalDir g v ∧ u ≠ v ∧
      g w ≠ g (w + u) ∧ g (w + v) = g (w + u) ∧
      g (w + u + v) = g (w + u) := by
  have fail := mt (affine_of_flat hg) hna
  push_neg at fail
  obtain ⟨u, v, hu, hv, z, h⟩ := fail
  have uv : u ≠ v := by
    rintro rfl
    rw [cancel_twice] at h
    exact h ((by decide : ∀ a b : 𝔽, a - b = b - a) _ _)
  refine ⟨u, v, ?_⟩
  rcases odd_square _ _ _ _ h with a | b | c | d
  · exact ⟨z, hu, hv, uv, a⟩
  · refine ⟨z + u, hu, hv, uv, ?_⟩
    simpa only [cancel_twice] using b
  · refine ⟨z + v, hu, hv, uv, ?_⟩
    simpa only [add_right_comm z v u, cancel_twice] using c
  · refine ⟨z + u + v, hu, hv, uv, ?_⟩
    simpa only [swap_cancel, cancel_twice] using d

/-- A translated test with the majority colour excludes any specified
pair. All translations use the same directions and colour. -/
theorem forbid_pair (hg : Aperiodic g) (hna : ¬ Affine g) :
    ∃ u v : V, MinimalDir g u ∧ MinimalDir g v ∧ u ≠ v ∧
      ∃ (q : 𝔽) (a : 𝔽 → 𝔽 → V), ∀ i j b c : 𝔽,
        g (a i j + b • u + c • v) = q ↔ (b, c) ≠ (i, j) := by
  obtain ⟨u,v,w,hu,hv,uv,hw,hv',huv⟩ := exceptional_plane hg hna
  have binary : ∀ x : 𝔽, x = 0 ∨ x = 1 := by decide
  have base (b c : 𝔽) :
      g (w + b • u + c • v) = g (w + u) ↔ (b, c) ≠ (0, 0) := by
    rcases binary b with rfl | rfl <;> rcases binary c with rfl | rfl <;>
      simp [hw,hv',huv]
  refine ⟨u,v,hu,hv,uv,g (w + u), fun i j => w + i • u + j • v, ?_⟩
  intro i j b c
  have sum : w + i • u + j • v + b • u + c • v =
      w + (i + b) • u + (j + c) • v := by
    rw [add_smul, add_smul]
    abel
  rw [sum, base]
  exact (by decide : ∀ i j b c : 𝔽, (i + b, j + c) ≠ (0, 0) ↔ (b, c) ≠ (i, j)) i j b c

theorem gate_identity : ∀ b c z : 𝔽,
    z = b * c ↔ (b, c + z) ≠ (1, 1) ∧ (b, z) ≠ (0, 1) := by decide

theorem copy_identity : ∀ b c : 𝔽,
    b = c ↔ (b, c) ≠ (1, 0) ∧ (b, c) ≠ (0, 1) := by decide

/-- The same three constants check both the copying of a bit across
directions and multiplication, using only tests of the given operation. -/
theorem boolean_gates (hg : Aperiodic g) (hna : ¬ Affine g) :
    ∃ (u v : V) (q : 𝔽) (a₁₀ a₀₁ a₁₁ : V),
      MinimalDir g u ∧ MinimalDir g v ∧ u ≠ v ∧
      (∀ b c : 𝔽, b = c ↔ g (a₁₀ + b • u + c • v) = q ∧
        g (a₀₁ + b • u + c • v) = q) ∧
      (∀ b c z : 𝔽, z = b * c ↔ g (a₁₁ + b • u + (c • v + z • v)) = q ∧
        g (a₀₁ + b • u + z • v) = q) := by
  obtain ⟨u,v,hu,hv,uv,q,a,h⟩ := forbid_pair hg hna
  refine ⟨u, v, q, a 1 0, a 0 1, a 1 1, hu, hv, uv, ?_, ?_⟩
  · intro b c
    rw [h, h, copy_identity]
  · intro b c z
    rw [← add_smul, h, h, gate_identity]

/-! ## Removing constants and concealing tests

The two steps have a common counting argument. A surjection `B` supplies
constants `B (a j)`. Replace `B` by a variable map `A` and require equality
of the two colourings. The resulting solutions correspond bijectively
to an old solution and a symmetry of the colouring.
-/

def Symmetry (g : V → 𝔽) := {T : V ≃ₗ[𝔽] V // ∀ z, g (T z) = g z}

variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]
  {A B : W →ₗ[𝔽] V}

/-- Equality after colouring implies equality of fibres up to a unique
linear symmetry. The auxiliary space need not be finite. -/
theorem factor_colours (hg : Aperiodic g) (hb : Function.Surjective B)
    (h : ∀ w, g (A w) = g (B w)) :
    ∃! T : Symmetry g, ∀ w, A w = T.val (B w) := by
  have fibres {w w' : W} (e : A w = A w') : B w = B w' := by
    apply eq_of_sub_eq_zero
    apply hg
    intro z
    obtain ⟨x, rfl⟩ := hb z
    rw [← map_sub, ← map_add, ← h, ← h, map_add, map_sub, e, sub_self, add_zero]
  let σ := Function.surjInv hb
  have sec (x : V) : B (σ x) = x := Function.surjInv_eq hb x
  let t := fun x => A (σ x)
  have inj : Function.Injective t := by
    intro x y he
    simpa only [sec] using fibres (w := σ x) (w' := σ y) he
  have surj := Finite.surjective_of_injective inj
  have factor (w : W) : A w = t (B w) := by
    obtain ⟨x, hx⟩ := surj (A w)
    have e : B (σ x) = B w := fibres hx
    rw [sec] at e
    exact hx.symm.trans (congrArg t e)
  let L : V →ₗ[𝔽] V :=
    { toFun := t
      map_add' := by
        intro x y
        obtain ⟨u, rfl⟩ := hb x
        obtain ⟨v, rfl⟩ := hb y
        rw [← map_add, ← factor, ← factor, ← factor, map_add]
      map_smul' := by
        intro c x
        obtain ⟨u, rfl⟩ := hb x
        rw [← map_smul, ← factor, ← factor, map_smul, RingHom.id_apply] }
  let T := LinearEquiv.ofBijective L ⟨inj, surj⟩
  have good (x : V) : g (T x) = g x := by
    change g (A (σ x)) = g x
    rw [h, sec]
  refine ⟨⟨T, good⟩, factor, ?_⟩
  intro U hU
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  obtain ⟨w, rfl⟩ := hb x
  exact (hU w).symm.trans (factor w)

variable {X J : Type*} [AddCommGroup X] [Module 𝔽 X]

/-- Linear tests on the columns `v`, with constants supplied by `B`. -/
def Tests (g : V → 𝔽) (v : J → X) (a : J → W) (y : J → 𝔽)
    (B : W →ₗ[𝔽] V) (L : X →ₗ[𝔽] V) : Prop :=
  ∀ j, g (L (v j) + B (a j)) = y j

/-- Works both for all tests on the images of constants and for any
shorter list that forces the very same equalities. -/
theorem count_replacements (hg : Aperiodic g) (hb : Function.Surjective B)
    (v : J → X) (a : J → W) (y : J → 𝔽) (check : (W →ₗ[𝔽] V) → Prop)
    (hc : ∀ A, check A ↔ ∀ w, g (A w) = g (B w)) :
    Nat.card {p : (W →ₗ[𝔽] V) × (X →ₗ[𝔽] V) //
      check p.1 ∧ Tests g v a y p.1 p.2} =
    Nat.card (Symmetry g) * Nat.card {L // Tests g v a y B L} := by
  let New := {p : (W →ₗ[𝔽] V) × (X →ₗ[𝔽] V) //
    check p.1 ∧ Tests g v a y p.1 p.2}
  let Old := {L // Tests g v a y B L}
  let f : Symmetry g × Old → New := fun ⟨T,L⟩ =>
    ⟨(T.val.toLinearMap.comp B, T.val.toLinearMap.comp L.val),
      (hc _).mpr (fun w => T.property (B w)), by
        intro j
        change g (T.val (L.val (v j)) + T.val (B (a j))) = y j
        rw [← map_add, T.property, L.property]⟩
  have inj : Function.Injective f := by
    rintro ⟨T,L⟩ ⟨U,M⟩ e
    have eq : T = U := by
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      obtain ⟨w, rfl⟩ := hb x
      exact congrArg (fun p : New => p.val.1 w) e
    subst U
    refine Prod.ext rfl ?_
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact T.val.injective (congrArg (fun p : New => p.val.2 x) e)
  have surj : Function.Surjective f := by
    rintro ⟨⟨A,L⟩,hA,hL⟩
    obtain ⟨T, hT, _⟩ := factor_colours hg hb ((hc A).mp hA)
    let M := T.val.symm.toLinearMap.comp L
    have back (x : X) : T.val (M x) = L x := T.val.apply_symm_apply (L x)
    have good : Tests g v a y B M := by
      intro j
      rw [← T.property, map_add, back, ← hT, hL]
    refine ⟨(T, ⟨M, good⟩), ?_⟩
    exact Subtype.ext (Prod.ext (LinearMap.ext (fun w => (hT w).symm)) (LinearMap.ext back))
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩).symm

variable {I : Type*} [Fintype I]

/-- Each nonempty fibre of `(A,B)` must contain more indexed columns
than the number of marks. -/
def Hits (w : I → W) (m : ℕ) (B : W →ₗ[𝔽] V) : Prop :=
  ∀ (A : W →ₗ[𝔽] V) (x : W),
    m < (univ.filter fun i => A (w i) = A x ∧ B (w i) = B x).card

omit [Fintype V] in
theorem unmarked_test (w : I → W) (S : Finset I) (hit : Hits w S.card B) :
    (∀ i ∉ S, g (A (w i)) = g (B (w i))) ↔ ∀ x, g (A x) = g (B x) := by
  constructor
  · intro h x
    obtain ⟨i, hi, hn⟩ := exists_mem_notMem_of_card_lt_card (hit A x)
    obtain ⟨ea, eb⟩ := (mem_filter.mp hi).2
    rw [← ea, ← eb]
    exact h i hn
  · exact fun h i _ => h (w i)

/-- For marked columns in the kernel of `B`, no constants are needed
in the original tests. The numerator acquires one symmetry factor. -/
theorem count_concealed (hg : Aperiodic g) (hb : Function.Surjective B)
    (w : I → W) (S : Finset I) (hit : Hits w S.card B)
    (zero : ∀ j : S, B (w j) = 0) (v : S → X) (y : S → 𝔽) :
    Nat.card {p : (W →ₗ[𝔽] V) × (X →ₗ[𝔽] V) //
      (∀ i ∉ S, g (p.1 (w i)) = g (B (w i))) ∧
      ∀ j : S, g (p.2 (v j) + p.1 (w j)) = y j} =
    Nat.card (Symmetry g) * Nat.card {L : X →ₗ[𝔽] V // ∀ j : S, g (L (v j)) = y j} := by
  simpa only [Tests, zero, add_zero] using
    count_replacements hg hb v (fun j => w j) y
      (fun A => ∀ i ∉ S, g (A (w i)) = g (B (w i))) (fun _ => unmarked_test w S hit)

/-! ## Independence in the explicit construction -/

section Powers

variable {K : Type*} [Field K]

/-- Vandermonde interpolation in moment form. Eliminate one point by
replacing the weight function `f x` with `f x * (x - a)`. -/
theorem moments_injective (S : Finset K) (f : K → K)
    (h : ∀ i : ℕ, i < S.card → ∑ x ∈ S, f x * x ^ i = 0) :
    ∀ x ∈ S, f x = 0 := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    have step (i : ℕ) (hi : i < S.card) :
        ∑ x ∈ S, f x * (x - a) * x ^ i = 0 := by
      have h₀ := h i (by rw [card_insert_of_notMem ha]; omega)
      have h₁ := h (i + 1) (by rw [card_insert_of_notMem ha]; omega)
      calc
        _ = ∑ x ∈ insert a S, f x * (x - a) * x ^ i := by
          rw [sum_insert ha, sub_self, mul_zero, zero_mul, zero_add]
        _ = (∑ x ∈ insert a S, f x * x ^ (i + 1)) -
            (∑ x ∈ insert a S, f x * x ^ i) * a := by
          rw [sum_mul, ← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h₁, h₀, zero_mul, sub_zero]
    have vanish (x : K) (hx : x ∈ S) : f x = 0 := by
      have zero := ih (fun x => f x * (x - a)) step x hx
      exact (mul_eq_zero.mp zero).resolve_right
        (sub_ne_zero.mpr fun e => ha (e ▸ hx))
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · have total := h 0 (by rw [card_insert_of_notMem ha]; omega)
      simpa only [pow_zero, mul_one, sum_insert ha, sum_eq_zero vanish, add_zero] using total
    · exact vanish x hx

variable [CharP K 2]

/-- In characteristic two every positive power sum up to `2*r` vanishes
if the odd ones do. -/
theorem complete_powers (S : Finset K) (r : ℕ)
    (odd : ∀ j : ℕ, j < r → ∑ x ∈ S, x ^ (2*j + 1) = 0)
    (n : ℕ) (hn : 0 < n) (hr : n ≤ 2*r) :
    ∑ x ∈ S, x ^ n = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.even_or_odd n with ⟨k,rfl⟩ | ⟨k,rfl⟩
    · have half := ih k (by omega) (by omega) (by omega)
      have squared := congrArg (frobenius K 2) half
      rw [map_sum, map_zero] at squared
      simp only [← two_mul, mul_comm 2 k, pow_mul]
      exact squared
    · exact odd k (by omega)

/-- No nonempty subset of at most twice as many nonzero field elements
as odd powers gives a zero sum of the corresponding columns. -/
theorem odd_powers_independent (S : Finset K) (r : ℕ)
    (hn : S.Nonempty) (hz : 0 ∉ S) (hs : S.card ≤ 2*r) :
    (∑ x ∈ S, fun j : Fin r => x ^ (2*j.val + 1)) ≠ 0 := by
  intro bad
  have odd (j : ℕ) (hj : j < r) : ∑ x ∈ S, x ^ (2*j + 1) = 0 := by
    simpa only [sum_apply, Pi.zero_apply] using congrFun bad ⟨j,hj⟩
  have eq (i : ℕ) (hi : i < S.card) : ∑ x ∈ S, x * x ^ i = 0 := by
    simp_rw [← pow_succ']
    exact complete_powers S r odd (i+1) (by omega) (by omega)
  obtain ⟨x,hx⟩ := hn
  have he : x = 0 := moments_injective S (fun y => y) eq x hx
  exact hz (he ▸ hx)

end Powers

/-! ## Character sums and the number of hits -/

def sign (a : 𝔽) : ℤ := if a = 0 then 1 else -1

private theorem sign_add : ∀ a b : 𝔽, sign (a + b) = sign a * sign b := by decide

/-- A nonzero binary vector pairs equally often to each bit. -/
theorem orthogonality (D : V ≃ₗ[𝔽] Module.Dual 𝔽 V) (x : V) :
    ∑ a : V, sign (D a x) = if x = 0 then (Fintype.card V : ℤ) else 0 := by
  by_cases hx : x = 0
  · simp [hx, sign]
  rw [if_neg hx]
  have ne := mt (Module.forall_dual_apply_eq_zero_iff 𝔽 x).mp hx
  obtain ⟨L, hL⟩ := not_forall.mp ne
  obtain ⟨u, rfl⟩ := D.surjective L
  have neg : sign (D u x) = -1 := if_neg hL
  have h : (∑ a : V, sign (D a x)) = ∑ a : V, -sign (D a x) := by
    apply Fintype.sum_equiv (Equiv.addRight u)
    intro a
    change sign (D a x) = -sign (D (a + u) x)
    rw [map_add, LinearMap.add_apply, sign_add, neg, mul_neg_one, neg_neg]
  rw [sum_neg_distrib] at h
  omega

/-- An absolute error bound for each nonzero linear functional.
This is the hypothesis supplied by an exponential sum estimate. -/
def BiasBound (w : I → W) (E : ℕ) : Prop :=
  ∀ L : W →ₗ[𝔽] 𝔽, L ≠ 0 → |∑ i, sign (L (w i))| ≤ (E : ℤ)

theorem fibre_count {w : I → W} {E : ℕ} (bias : BiasBound w E)
    (L : W →ₗ[𝔽] V) (x : W) :
    Fintype.card I ≤ Fintype.card V * ((univ.filter fun i => L (w i) = L x).card + E) := by
  let D := (Module.finBasis 𝔽 V).toDualEquiv
  let f (a : V) (i : I) := sign (D a (L (w i) - L x))
  have estimate (a : V) :
      (if a = 0 then (Fintype.card I : ℤ) else 0) ≤ (∑ i, f a i) + (E : ℤ) := by
    by_cases ha : a = 0
    · simp [ha, f, sign]
    rw [if_neg ha]
    let ℓ := (D a).comp L
    have shift (i : I) : f a i = sign (ℓ (w i)) * sign (D a (-L x)) := by
      unfold f
      rw [sub_eq_add_neg, map_add, sign_add]
      rfl
    simp_rw [shift, ← sum_mul]
    by_cases h : ℓ = 0
    · have hn : D a (-L x) = 0 := by
        rw [map_neg]
        change -ℓ x = 0
        rw [h, LinearMap.zero_apply, neg_zero]
      simp [h,hn,sign]
      omega
    · obtain ⟨lo, hi⟩ := abs_le.mp (bias ℓ h)
      rcases (by decide : ∀ b : 𝔽, sign b = 1 ∨ sign b = -1) (D a (-L x)) with hb | hb
      · rw [hb, mul_one]
        omega
      · rw [hb, mul_neg_one]
        omega
  have bound := sum_le_sum (s := univ) (fun a _ => estimate a)
  have total (i : I) : ∑ a, f a i =
      (if L (w i) = L x then 1 else 0) * (Fintype.card V : ℤ) := by
    unfold f
    rw [orthogonality, sub_eq_zero, ite_mul, one_mul, zero_mul]
  rw [sum_add_distrib, sum_comm] at bound
  simp_rw [total, ← sum_mul, sum_boole] at bound
  simp only [sum_ite_eq', mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul] at bound
  rw [mul_comm _ (Fintype.card V : ℤ), ← mul_add] at bound
  exact_mod_cast bound

/-- The estimate also applies to the simultaneous fibres of any pair of
linear maps, including maps for which the product fails to be onto. -/
theorem hits_of_bias {w : I → W} {E m : ℕ} (bias : BiasBound w E)
    (size : Fintype.card V ^ 2 * (m + E) < Fintype.card I)
    (B : W →ₗ[𝔽] V) : Hits w m B := by
  intro A x
  have count := fibre_count bias (A.prod B) x
  simp only [Fintype.card_prod, LinearMap.prod_apply, Pi.prod, Prod.mk.injEq, ← sq] at count
  by_contra! h
  exact size.not_ge (count.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)))

/-! ## Linear independence from a singleton fibre -/

section Singleton

omit [Fintype V] in
/-- For a singleton fibre and even rows, a successful old solution
has a unique extension. The predicate `keep` permits arbitrary deletions
of old tests while keeping every new test. -/
theorem singleton_count {a : V} {b : 𝔽} (single : ∀ z, g z = b ↔ z = a)
    (E : J → I → 𝔽) (even : ∀ j, ∑ i, E j i = 0)
    (v : J → X) (y : J → 𝔽) (keep : J → Prop) :
    Nat.card {p : (I → V) × (X →ₗ[𝔽] V) //
      (∀ i, g (p.1 i) = b) ∧
      ∀ j, keep j → g (p.2 (v j) + ∑ i, E j i • p.1 i) = y j} =
    Nat.card {L : X →ₗ[𝔽] V // ∀ j, keep j → g (L (v j)) = y j} := by
  have erase (j : J) : ∑ i, E j i • a = 0 := by rw [← sum_smul, even, zero_smul]
  let New := {p : (I → V) × (X →ₗ[𝔽] V) //
    (∀ i, g (p.1 i) = b) ∧
    ∀ j, keep j → g (p.2 (v j) + ∑ i, E j i • p.1 i) = y j}
  let Old := {L : X →ₗ[𝔽] V // ∀ j, keep j → g (L (v j)) = y j}
  let f : Old → New := fun L =>
    ⟨(fun _ => a, L.val), (fun _ => (single _).mpr rfl), by
      intro j hj
      simpa only [erase, add_zero] using L.property j hj⟩
  have inj : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun p : New => p.val.2) he)
  have surj : Function.Surjective f := by
    rintro ⟨⟨Z,L⟩,hZ,hL⟩
    have forced : Z = fun _ => a := funext fun i => (single _).mp (hZ i)
    subst Z
    have pass : ∀ j, keep j → g (L (v j)) = y j := by
      intro j hj
      simpa only [erase, add_zero] using hL j hj
    exact ⟨⟨L, pass⟩, rfl⟩
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj, surj⟩).symm

variable [Fintype J]

def weight {K : Type*} [Fintype K] (x : K → 𝔽) : ℕ :=
  (univ.filter fun i => x i ≠ 0).card

/-- The extra coordinates alone rule out short dependencies, for any
choice of the old coordinates. A nonzero old coefficient word forces
at least the minimum distance many new columns in the dependency. -/
theorem singleton_independence (E : J → I → 𝔽) (d : ℕ)
    (dist : ∀ c : J → 𝔽, c ≠ 0 → d ≤ weight (∑ j, c j • E j))
    (c : J → 𝔽) (f : I → 𝔽)
    (small : weight c + weight f ≤ d)
    (rel : (∑ j, c j • E j) + (∑ i, f i • (Pi.single i (1 : 𝔽) : I → 𝔽)) = 0) :
    c = 0 ∧ f = 0 := by
  have basis : (∑ i, f i • (Pi.single i (1 : 𝔽) : I → 𝔽)) = f := by
    funext i
    rw [sum_apply]
    simp [Pi.single_apply, smul_eq_mul, mul_ite]
  rw [basis] at rel
  have code : (∑ j, c j • E j) = f := by
    calc
      _ = (∑ j, c j • E j) + f + f := (cancel_twice _ _).symm
      _ = f := by rw [rel, zero_add]
  have zero : c = 0 := by
    by_contra ne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
    have pos : 0 < weight c := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have large := dist c ne
    rw [code] at large
    omega
  exact ⟨zero, by simpa [zero] using code.symm⟩

/-- No one-report assignment fits the three additional nonmarks, and
exactly six two-report assignments. -/
theorem report_counts :
    Fintype.card {p : 𝔽 × 𝔽 // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0} = 0 ∧
    Fintype.card {p : (𝔽 × 𝔽) × (𝔽 × 𝔽) // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 + p.2 ≠ 0} = 6 :=
  by decide

end Singleton

/-! ## Arbitrary prescribed values on independent columns -/

/-- Binary linear independence follows from the odd-power sum
obstruction. The old components of the columns are arbitrary. -/
theorem power_columns {K : Type*} [Field K] [CharP K 2] [Module 𝔽 K]
    {r : ℕ} (z : I → K) (inj : Function.Injective z) (nz : ∀ i, z i ≠ 0)
    (size : Fintype.card I ≤ 2*r) (old : I → X) :
    LinearIndependent 𝔽 (fun i => (old i, fun j : Fin r => z i ^ (2*j.val + 1))) := by
  apply LinearIndependent.of_comp (LinearMap.snd 𝔽 X (Fin r → K))
  apply Fintype.linearIndependent_iff.mpr
  intro a eq i
  by_contra ne
  let S := univ.filter fun j => a j ≠ 0
  have mem : i ∈ S := mem_filter.mpr ⟨mem_univ _, ne⟩
  have miss : 0 ∉ S.image z := by
    intro h
    obtain ⟨j, _, hj⟩ := mem_image.mp h
    exact nz j hj
  have bound : (S.image z).card ≤ 2*r :=
    card_image_le.trans ((card_le_univ S).trans size)
  apply odd_powers_independent _ _ (image_nonempty.mpr ⟨i,mem⟩) miss bound
  rw [sum_image inj.injOn, ← eq]
  unfold S
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  change (if a j ≠ 0 then _ else _) = a j • (fun b : Fin r => z j ^ (2*b.val + 1))
  rcases (by decide : ∀ b : 𝔽, b = 0 ∨ b = 1) (a j) with h | h <;> simp [h]

/-- Independent columns can be assigned arbitrary vector values. -/
theorem projection_onto {v : J → X} (ind : LinearIndependent 𝔽 v) (y : J → W) :
    ∃ L : X →ₗ[𝔽] W, ∀ j, L (v j) = y j := by
  let U := Submodule.span 𝔽 (Set.range v)
  obtain ⟨L,hL⟩ := LinearMap.exists_extend ((Finsupp.linearCombination 𝔽 y).comp ind.repr)
  refine ⟨L, ?_⟩
  intro j
  let u : U := ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩
  have e := LinearMap.congr_fun hL u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ind.repr_eq_single j u rfl,
    Finsupp.linearCombination_single, one_smul] at e
  exact e

/-- Pushforward of the uniform law by a surjective linear map. The
identity is written after clearing the two finite cardinalities. -/
theorem uniform_image (L : X →ₗ[𝔽] W) (onto : Function.Surjective L) (P : W → Prop) :
    Nat.card {x // P (L x)} * Nat.card W = Nat.card X * Nat.card {w // P w} := by
  let s := Function.surjInv onto
  have sec (w : W) : L (s w) = w := Function.surjInv_eq onto w
  let split : {x // P (L x)} ≃ LinearMap.ker L × {w // P w} :=
    { toFun := fun x =>
        (⟨x.val - s (L x.val), by rw [LinearMap.mem_ker, map_sub, sec, sub_self]⟩,
          ⟨L x.val, x.property⟩)
      invFun := fun p => ⟨p.1.val + s p.2.val, by
        rw [map_add, LinearMap.mem_ker.mp p.1.property, zero_add, sec]
        exact p.2.property⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨⟨x,hx⟩,⟨w,hw⟩⟩
        have e : L (x + s w) = w := by rw [map_add, LinearMap.mem_ker.mp hx, zero_add, sec]
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext e)
        change x + s w - s (L (x + s w)) = x
        rw [e, add_sub_cancel_right] }
  rw [Nat.card_congr split, Nat.card_prod, (LinearMap.ker L).card_eq_card_quotient_mul_card,
    Nat.card_congr (L.quotKerEquivOfSurjective onto).toEquiv]
  ring

omit [Fintype V] in
/-- The marginal probability is exactly the product of the one-position
probabilities, with all denominators cleared. -/
theorem product_law {v : I → X} (ind : LinearIndependent 𝔽 v)
    (g : V → 𝔽) (y : I → 𝔽) :
    Nat.card {L : X →ₗ[𝔽] V // ∀ i, g (L (v i)) = y i} * Nat.card V ^ Nat.card I =
      Nat.card (X →ₗ[𝔽] V) * ∏ i, Nat.card {z : V // g z = y i} := by
  let e : (X →ₗ[𝔽] V) →ₗ[𝔽] (I → V) :=
    { toFun := fun L i => L (v i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have surj : Function.Surjective e := by
    intro z
    obtain ⟨L,hL⟩ := projection_onto ind z
    exact ⟨L, funext hL⟩
  let split : {z : I → V // ∀ i, g (z i) = y i} ≃ ((i : I) → {z : V // g z = y i}) :=
    { toFun := fun z i => ⟨z.val i, z.property i⟩
      invFun := fun z => ⟨fun i => (z i).val, fun i => (z i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := uniform_image e surj (fun z => ∀ i, g (z i) = y i)
  rw [Nat.card_fun, Nat.card_congr split, Nat.card_pi] at h
  exact h

/-! ## Enforcing the first feasible number of reports

Introduce columns `H x` and `u + H x` for each nonzero `x` in the
desired target space. Require all of them to be nonzero. At the target
dimension this forces `u = 0`. In one extra dimension a nonzero `u`
outside the image of `H` satisfies every shifted nonmark.
-/

def Guard (H : V →ₗ[𝔽] W) (u : W) : Prop :=
  ∀ x, x ≠ 0 → H x ≠ 0 ∧ u + H x ≠ 0

omit [Fintype V] in
theorem guard_injective {H : V →ₗ[𝔽] W} {u : W}
    (h : Guard H u) : Function.Injective H := by
  intro x y xy
  apply eq_of_sub_eq_zero
  by_contra ne
  exact (h _ ne).1 (by rw [map_sub, xy, sub_self])

theorem guard_smaller [Fintype W] (lt : Fintype.card W < Fintype.card V)
    (H : V →ₗ[𝔽] W) (u : W) : ¬ Guard H u :=
  fun h => lt.not_ge (Fintype.card_le_of_injective _ (guard_injective h))

theorem guard_same (H : V →ₗ[𝔽] V) (u : V) :
    Guard H u ↔ Function.Bijective H ∧ u = 0 := by
  constructor
  · intro h
    have inj := guard_injective h
    have surj := Finite.surjective_of_injective inj
    refine ⟨⟨inj,surj⟩, ?_⟩
    obtain ⟨x,rfl⟩ := surj u
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact False.elim ((h x hx).2 (twice _))
  · rintro ⟨⟨inj,_⟩,rfl⟩ x hx
    have ne : H x ≠ 0 := fun e => hx (inj (e.trans H.map_zero.symm))
    exact ⟨ne, by simpa only [zero_add] using ne⟩

/-- Any remaining system of tests contributes its original solution
count times the order of the general linear group. -/
theorem guard_count {Y : Type*} (P : V → Y → Prop) :
    Nat.card {p : (V →ₗ[𝔽] V) × V × Y // Guard p.1 p.2.1 ∧ P p.2.1 p.2.2} =
      Nat.card (V ≃ₗ[𝔽] V) * Nat.card {y // P 0 y} := by
  let New := {p : (V →ₗ[𝔽] V) × V × Y // Guard p.1 p.2.1 ∧ P p.2.1 p.2.2}
  let f : (V ≃ₗ[𝔽] V) × {y // P 0 y} → New := fun ⟨T,y⟩ =>
    ⟨(T.toLinearMap, 0, y.val), (guard_same _ _).mpr ⟨T.bijective, rfl⟩, y.property⟩
  have inj : Function.Injective f := by
    rintro ⟨T,y⟩ ⟨U,z⟩ he
    refine Prod.ext (LinearEquiv.ext ?_) (Subtype.ext ?_)
    · exact fun v => congrArg (fun p : New => p.val.1 v) he
    · exact congrArg (fun p : New => p.val.2.2) he
  have surj : Function.Surjective f := by
    rintro ⟨⟨H,u,y⟩,h,hy⟩
    obtain ⟨bij,rfl⟩ := (guard_same H u).mp h
    exact ⟨(LinearEquiv.ofBijective H bij, ⟨y,hy⟩), rfl⟩
  rw [← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective f ⟨inj,surj⟩).symm

/-- Shift only the prescribed nonzero tests. With one additional bit
all old variables may be set to zero, for every target simultaneously. -/
theorem guard_larger (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    (v : J → X) (mark : J → Prop) :
    ∃ (H : V →ₗ[𝔽] V × 𝔽) (u : V × 𝔽) (L : X →ₗ[𝔽] V × 𝔽),
      Guard H u ∧ ∀ j, if mark j then L (v j) = 0 else u + L (v j) ≠ 0 := by
  refine ⟨LinearMap.inl 𝔽 V 𝔽, (0,1), 0, ?_, ?_⟩
  · intro x hx
    simp [hx, Prod.ext_iff]
  · intro j
    split <;> simp


end
end LogicGate
