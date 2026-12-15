import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension expansion and the common part of maximum isotropic subspaces

Fix a family of bilinear forms on a finite-dimensional space V. Write N(X)
for the sum of their images on X in the dual of V. For a reciprocal family
the deficit dim X - dim N(X) cannot decrease when we first pass to the
common radical of the restrictions to X, then intersect with every maximum
isotropic subspace. Thus any failure of expansion already occurs inside
their intersection. Alternating forms are reciprocal over every field.

All dimension comparisons are stated additively to allow negative deficits.
-/

namespace Isotropy20
open Module Submodule

variable {k V ι : Type*} [Field k] [AddCommGroup V] [Module k V]

abbrev Family (k V ι : Type*) [Field k] [AddCommGroup V] [Module k V] :=
  ι → (V →ₗ[k] Dual k V)

/-- Only symmetry of simultaneous orthogonality will be used. -/
def Reciprocal (ω : Family k V ι) : Prop :=
  ∀ x y : V, (∀ i, ω i x y = 0) → ∀ i, ω i y x = 0

def N (ω : Family k V ι) (X : Submodule k V) : Submodule k (Dual k V) :=
  ⨆ i, X.map (ω i)

def Orthogonal (ω : Family k V ι) (X Y : Submodule k V) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ i, ω i x y = 0

def Isotropic (ω : Family k V ι) (X : Submodule k V) : Prop :=
  Orthogonal ω X X

def Maximum (ω : Family k V ι) (K : Submodule k V) : Prop :=
  Isotropic ω K ∧ ∀ X, Isotropic ω X → finrank k X ≤ finrank k K

def core (ω : Family k V ι) : Submodule k V := ⨅ K, ⨅ _ : Maximum ω K, K

def radical (ω : Family k V ι) (X : Submodule k V) : Submodule k V :=
  X ⊓ (N ω X).dualCoannihilator

variable {ω : Family k V ι} {X Y K : Submodule k V}

theorem alternating (h : ∀ i, (ω i).IsAlt) : Reciprocal ω := by
  intro x y hxy i
  rw [← (h i).neg x y, hxy i, neg_zero]

theorem core_le (h : Maximum ω K) : core ω ≤ K :=
  iInf_le_of_le K (iInf_le _ h)

theorem N_mono (ω : Family k V ι) (h : X ≤ Y) : N ω X ≤ N ω Y :=
  iSup_mono fun _ => map_mono h

theorem image_mem (ω : Family k V ι) {x : V} (hx : x ∈ X) (i : ι) :
    ω i x ∈ N ω X :=
  (le_iSup (fun j => X.map (ω j)) i) (mem_map_of_mem hx)

theorem orthogonal_iff :
    Orthogonal ω X Y ↔ Y ≤ (N ω X).dualCoannihilator := by
  constructor
  · intro h
    have inc : N ω X ≤ Y.dualAnnihilator := by
      apply iSup_le
      intro i f hf
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hf
      exact (mem_dualAnnihilator _).mpr fun y hy => h x hx y hy i
    intro y hy
    exact (mem_dualCoannihilator _).mpr fun f hf =>
      (mem_dualAnnihilator f).mp (inc hf) y hy
  · intro h x hx y hy i
    exact (mem_dualCoannihilator y).mp (h hy) _ (image_mem ω hx i)

theorem Isotropic.mono (hY : Isotropic ω Y) (h : X ≤ Y) : Isotropic ω X :=
  fun x hx y hy => hY x (h hx) y (h hy)

theorem Orthogonal.swap (hr : Reciprocal ω) (h : Orthogonal ω X Y) :
    Orthogonal ω Y X := fun y hy x hx => hr x y (h x hx y hy)

theorem sum_isotropic (hr : Reciprocal ω) (hx : Isotropic ω X)
    (hy : Isotropic ω Y) (hxy : Orthogonal ω X Y) : Isotropic ω (X ⊔ Y) := by
  intro v hv w hw i
  obtain ⟨x, hx', y, hy', rfl⟩ := mem_sup.mp hv
  obtain ⟨x', hx'', y', hy'', rfl⟩ := mem_sup.mp hw
  rw [map_add (ω i) x y, LinearMap.add_apply, map_add, map_add,
    hx x hx' x' hx'' i, hxy x hx' y' hy'' i,
    hxy.swap hr y hy' x' hx'' i, hy y hy' y' hy'' i]
  simp

theorem radical_isotropic (ω : Family k V ι) (X : Submodule k V) :
    Isotropic ω (radical ω X) := by
  have h : Orthogonal ω X (radical ω X) := orthogonal_iff.mpr inf_le_right
  exact fun x hx y hy => h x hx.1 y hy

variable [FiniteDimensional k V]

/-- The rank lost in restricting P to X is at least dim W whenever
W is a subspace of P annihilating X. -/
theorem restriction_bound {P W : Submodule k (Dual k V)} (h : W ≤ P)
    (hz : X ≤ W.dualCoannihilator) :
    finrank k X + finrank k W ≤
      finrank k (X ⊓ P.dualCoannihilator : Submodule k V) + finrank k P := by
  have bound := finrank_mono (sup_le hz (dualCoannihilator_anti h))
  have sum := finrank_sup_add_finrank_inf_eq X P.dualCoannihilator
  have hp := Subspace.finrank_add_finrank_dualCoannihilator_eq P
  have hw := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  omega

/-- The common radical of the restrictions to X retains at least
the deficit of X, including when X itself is not isotropic. -/
theorem radical_bound (hr : Reciprocal ω) (X : Submodule k V) :
    finrank k X + finrank k (N ω (radical ω X)) ≤
      finrank k (radical ω X) + finrank k (N ω X) := by
  have h : Orthogonal ω X (radical ω X) := orthogonal_iff.mpr inf_le_right
  exact restriction_bound (N_mono ω inf_le_left) (orthogonal_iff.mp (h.swap hr))

/-- Intersecting an isotropic X with a maximum isotropic K cannot
decrease the deficit. -/
theorem intersection_bound (hr : Reciprocal ω) (hx : Isotropic ω X)
    (hk : Maximum ω K) :
    finrank k X + finrank k (N ω (X ⊓ K)) ≤
      finrank k (X ⊓ K : Submodule k V) + finrank k (N ω X) := by
  let Z := K ⊓ (N ω X).dualCoannihilator
  have hz : Z ≤ K := inf_le_left
  have hsum := hk.2 _ (sum_isotropic hr hx (hk.1.mono hz)
    (orthogonal_iff.mpr inf_le_right))
  have hdim := finrank_sup_add_finrank_inf_eq X Z
  have hmeet : X ⊓ Z = X ⊓ K := by
    exact le_antisymm (inf_le_inf_left _ hz)
      (le_inf inf_le_left (le_inf inf_le_right
        (le_trans inf_le_left (orthogonal_iff.mp hx))))
  rw [hmeet] at hdim
  have kill : Orthogonal ω (X ⊓ K) K :=
    fun x hx' y hy => hk.1 x hx'.2 y hy
  have hrank := restriction_bound (N_mono ω (show X ⊓ K ≤ X from inf_le_left))
    (orthogonal_iff.mp kill)
  change finrank k K + _ ≤ finrank k Z + _ at hrank
  omega

/-- No finiteness assumption on the family of forms or on the number
of maximum subspaces is needed. Each strict intersection lowers dimension. -/
theorem isotropic_core_bound (hr : Reciprocal ω) (hx : Isotropic ω X) :
    finrank k X + finrank k (N ω (X ⊓ core ω)) ≤
      finrank k (X ⊓ core ω : Submodule k V) + finrank k (N ω X) := by
  generalize hdim : finrank k X = n
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hsub : X ≤ core ω
    · rw [inf_eq_left.mpr hsub, hdim]
    have hstep : ∃ K, Maximum ω K ∧ ¬X ≤ K := by
      by_contra! hall
      exact hsub (le_iInf fun K => le_iInf fun hk => hall K hk)
    obtain ⟨K, hk, hstrict⟩ := hstep
    have hsmall := finrank_lt_finrank_of_lt (inf_lt_left.mpr hstrict)
    have hrec := ih _ (hsmall.trans_eq hdim) (hx.mono inf_le_left) rfl
    rw [inf_assoc, inf_eq_right.mpr (core_le hk)] at hrec
    have hfirst := intersection_bound hr hx hk
    omega

/-- Every failure of expansion can be witnessed in the core. -/
theorem core_bound (hr : Reciprocal ω) (X : Submodule k V) :
    finrank k X + finrank k (N ω (radical ω X ⊓ core ω)) ≤
      finrank k (radical ω X ⊓ core ω : Submodule k V) + finrank k (N ω X) := by
  have h₁ := radical_bound hr X
  have h₂ := isotropic_core_bound hr (radical_isotropic ω X)
  omega

theorem expansion_iff_core (hr : Reciprocal ω) :
    (∀ X : Submodule k V, finrank k X ≤ finrank k (N ω X)) ↔
    (∀ Y : Submodule k V, Y ≤ core ω → finrank k Y ≤ finrank k (N ω Y)) := by
  constructor
  · exact fun h Y _ => h Y
  · intro h X
    have bound := core_bound hr X
    have step := h (radical ω X ⊓ core ω) inf_le_right
    omega

/-- In particular, a trivial common intersection gives expansion on
all subspaces. -/
theorem expansion (hr : Reciprocal ω) (hc : core ω = ⊥) (X : Submodule k V) :
    finrank k X ≤ finrank k (N ω X) := by
  apply (expansion_iff_core hr).mpr _ X
  intro Y hY
  rw [hc] at hY
  rw [le_bot_iff.mp hY, finrank_bot]
  exact Nat.zero_le _

/-- Quantitative size bound in the presence of a nontrivial core. -/
theorem maximum_size (hr : Reciprocal ω) (hk : Maximum ω K) :
    2 * finrank k K + finrank k (N ω (core ω)) ≤ finrank k V + finrank k (core ω) := by
  have h₁ := isotropic_core_bound hr hk.1
  rw [inf_eq_right.mpr (core_le hk)] at h₁
  have h₂ := finrank_mono (orthogonal_iff.mp hk.1)
  have h₃ := Subspace.finrank_add_finrank_dualCoannihilator_eq (N ω K)
  omega

theorem size_zero_core (hr : Reciprocal ω) (hc : core ω = ⊥) (hk : Maximum ω K) :
    2 * finrank k K ≤ finrank k V := by
  have h := maximum_size hr hk
  rw [hc, finrank_bot] at h
  omega

omit [FiniteDimensional k V] in
/-- A separating family of coordinates, each set to zero by some maximum
isotropic subspace, forces a trivial core. -/
theorem zero_core_of_deletions {J : Type*} (x : J → Dual k V)
    (hsep : ∀ v, (∀ j, x j v = 0) → v = 0)
    (hdel : ∀ j, ∃ K, Maximum ω K ∧ K ≤ LinearMap.ker (x j)) : core ω = ⊥ := by
  apply (core ω).eq_bot_iff.mpr
  intro v hv
  apply hsep
  intro j
  obtain ⟨K, hk, hz⟩ := hdel j
  exact LinearMap.mem_ker.mp (hz (core_le hk hv))

/-- The numerical size bound in the deletion argument, once the lifted
isotropic subspaces and the strict global dimension cutoff are known. -/
theorem deletion_bound {J : Type*} [Nonempty J] (hr : Reciprocal ω)
    (x : J → Dual k V) (hsep : ∀ v, (∀ j, x j v = 0) → v = 0)
    (m : ℕ) (hglobal : ∀ X, Isotropic ω X → finrank k X + m < finrank k V)
    (hdel : ∀ j, ∃ K, Isotropic ω K ∧ K ≤ LinearMap.ker (x j) ∧
      finrank k V ≤ finrank k K + m + 1) :
    core ω = ⊥ ∧ finrank k V ≤ 2 * m + 2 := by
  have max_of : ∀ K, Isotropic ω K → finrank k V ≤ finrank k K + m + 1 →
      Maximum ω K := by
    intro K hk hdim
    refine ⟨hk, ?_⟩
    intro X hx
    have := hglobal X hx
    omega
  have hc : core ω = ⊥ := by
    apply zero_core_of_deletions x hsep
    intro j
    obtain ⟨K, hk, hz, hd⟩ := hdel j
    exact ⟨K, max_of K hk hd, hz⟩
  obtain ⟨j⟩ := ‹Nonempty J›
  obtain ⟨K, hk, _, hd⟩ := hdel j
  have hsize := size_zero_core hr hc (max_of K hk hd)
  exact ⟨hc, by omega⟩

/-- The final linear algebra step after differentiating and specializing
the kernel equation. Each nonzero image line is hit by the chosen vector,
and the resulting covector is in the restricted image of η. -/
theorem kernel_contradiction (hr : Reciprocal ω) (hc : core ω = ⊥)
    (W : Submodule k V) (η : V →ₗ[k] Dual k V) (x : V) (hx : x ∈ W)
    (hker : η x = 0) (hline : ∀ i, finrank k (W.map (ω i)) ≤ 1)
    (hhit : ∀ i, W.map (ω i) ≠ ⊥ → ω i x ≠ 0)
    (hderiv : ∀ i, ω i x ∈ W.map η) : x = 0 := by
  have him : N ω W ≤ W.map η := by
    apply iSup_le
    intro i
    by_cases hz : W.map (ω i) = ⊥
    · exact hz.le.trans bot_le
    have incl : span k {ω i x} ≤ W.map (ω i) :=
      (span_singleton_le_iff_mem _ _).mpr (mem_map_of_mem hx)
    have equal : span k {ω i x} = W.map (ω i) := by
      apply eq_of_le_of_finrank_eq incl
      apply le_antisymm (finrank_mono incl)
      rw [finrank_span_singleton (hhit i hz)]
      exact hline i
    rw [← equal]
    exact (span_singleton_le_iff_mem _ _).mpr (hderiv i)
  have h := (expansion hr hc W).trans (finrank_mono him)
  have hdim := (η.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at hdim
  have hz : LinearMap.ker (η.domRestrict W) = ⊥ := by
    apply finrank_eq_zero.mp
    omega
  have hmem : (⟨x, hx⟩ : W) ∈ LinearMap.ker (η.domRestrict W) :=
    LinearMap.mem_ker.mpr hker
  rw [hz, mem_bot] at hmem
  exact congrArg Subtype.val hmem

end Isotropy20
