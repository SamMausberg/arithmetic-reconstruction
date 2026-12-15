import Arithmetic.Foundations.Completion.FactorSharp16
import Arithmetic.Foundations.Completion.Schur16

/-!
# Stability near the sharp factor-analysis cutoff

The unforced labels in Chapter 53 have associated pairs of rows. If
deleting one such label permits a realization, all surviving labels
except those with changed squares supply rows we could use to restore it.
For a failed instance the deleted pair therefore lies outside their span.

`Pivot.pair_separation` deduces this separation property from the pivot and
the deletion hypotheses. `stability` uses the property to choose independent
linear functionals, each supported on at most r labels. The deficit from
the sharp cutoff bounds both the number of labels with several nonzero
coordinates and the number of missing coordinates times r.

`Pivot.near_equality` combines these arguments. When the deficit is less
than r, the coordinates give an isomorphism and each axis contains between
r − ε and r labels.
-/

namespace FactorStability
open Module Finset
open scoped Classical
noncomputable section

variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype I] [Fintype J]

/-- A label can be separated from all but at most r labels, including itself. -/
def Separated (K : Type*) [Field K] [Module K V] (x : I → V) (r : ℕ) : Prop :=
  ∀ i, ∃ T : Finset I, T.card ≤ r ∧ x i ∉ Submodule.span K (x '' (↑T : Set I)ᶜ)

/-- Labels on which a functional is nonzero. -/
def support (x : I → V) (f : Dual K V) : Finset I :=
  univ.filter fun i => f (x i) ≠ 0

/-- Nonzero coordinates of a vector. -/
def active (f : J → Dual K V) (v : V) : Finset J :=
  univ.filter fun j => f j v ≠ 0

/-- Labels with more than one nonzero coordinate. -/
def mixed (x : I → V) (f : J → Dual K V) : Finset I :=
  univ.filter fun i => 1 < (active f (x i)).card

section DisjointMinor

open Matrix

variable {F U H : Type} [Field F] [Fintype U] [Fintype H] [DecidableEq H]

/-- The rank of the disjoint pivot together with the remaining rows and
columns. Every change to a predicted square contributes exactly one. -/
theorem disjoint_minor (A E : Matrix H H F) (B : Matrix H U F)
    (C : Matrix U H F) (D : Matrix U U F) (hA : A * E = 1) (hE : E * A = 1)
    (ho : ∀ i j, i ≠ j → D i j = (C * E * B) i j) :
    (fromBlocks A B C D).rank = Fintype.card H +
      (univ.filter fun i => D i i ≠ (C * E * B) i i).card := by
  have he : D - C * E * B = diagonal (fun i => D i i - (C * E * B) i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      rw [diagonal_apply_eq, sub_apply]
    · rw [diagonal_apply_ne _ hij, sub_apply, ho i j hij, sub_self]
  rw [Schur16.rank_schur _ E _ _ _ hA hE, he, rank_diagonal, Fintype.card_subtype]
  simp only [ne_eq, sub_eq_zero]

end DisjointMinor

/-- A rectangular block of pairings has rank at most the dimension of the
space carrying the form. This also applies to degenerate forms. -/
theorem pairing_rank {T : Type*} [FiniteDimensional K V] (D : LinearMap.BilinForm K V)
    (u : T → V) (v : I → V) :
    (Matrix.of fun j i => D (u j) (v i)).rank ≤ finrank K V := by
  let L : V →ₗ[K] (T → K) := LinearMap.pi fun j => D (u j)
  rw [Matrix.rank_eq_finrank_span_cols]
  refine (Submodule.finrank_mono ?_).trans (LinearMap.finrank_range_le L)
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact ⟨v i, rfl⟩

section Pivot

open Matrix

variable {F A H : Type} [Field F] [DecidableEq A] [Fintype H] [DecidableEq H]

/-- A nonsingular cross-pivot with its two index lists. The remaining
indices R are disjoint from both lists. -/
structure Pivot (H : Type) [Fintype H] [DecidableEq H]
    (σ : A → A → F) (s R : Finset A) where
  row : H → A
  col : H → A
  row_mem : ∀ j, row j ∈ s
  col_mem : ∀ j, col j ∈ s
  separate : ∀ j k, row j ≠ col k
  row_out : ∀ j, row j ∉ R
  col_out : ∀ j, col j ∉ R
  subset : R ⊆ s
  inv : Matrix H H F
  right_inv : (Matrix.of fun j k => σ (row j) (col k)) * inv = 1
  left_inv : inv * (Matrix.of fun j k => σ (row j) (col k)) = 1

variable {σ : A → A → F} {s R : Finset A} (P : Pivot H σ s R)

/-- The Schur prediction, including its diagonal. -/
def Pivot.predict : Matrix A A F :=
  (Matrix.of fun i j => σ i (P.col j)) * P.inv * (Matrix.of fun k l => σ (P.row k) l)

/-- The candidate obtained by appending a row and a distinct column. -/
def Pivot.border (i j : A) : Matrix (H ⊕ Unit) (H ⊕ Unit) F :=
  fromBlocks (Matrix.of fun k l => σ (P.row k) (P.col l))
    (Matrix.of fun k _ => σ (P.row k) j) (Matrix.of fun _ l => σ i (P.col l))
    (Matrix.of fun _ _ => σ i j)

omit [DecidableEq A] in
/-- If no single disjoint extension raises the rank, every off-diagonal
entry in the remainder agrees with the prediction. -/
lemma Pivot.predict_of_maximal
    (hm : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (P.border i j).rank ≤ Fintype.card H) :
    ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j := by
  intro i hi j hj hij
  have h := hm i hi j hj hij
  let Y : Matrix H Unit F := Matrix.of fun k _ => σ (P.row k) j
  let X : Matrix Unit H F := Matrix.of fun _ l => σ i (P.col l)
  let G : Matrix Unit Unit F := Matrix.of fun _ _ => σ i j
  have ho (k l : Unit) (hne : k ≠ l) : G k l = (X * P.inv * Y) k l :=
    (hne (Subsingleton.elim _ _)).elim
  rw [border, disjoint_minor _ P.inv Y X G P.right_inv P.left_inv ho] at h
  by_contra hne
  have hpos : 0 < (univ.filter fun k => G k k ≠ (X * P.inv * Y) k k).card :=
    card_pos.mpr ⟨(), mem_filter.mpr ⟨mem_univ _, hne⟩⟩
  omega

variable {Z : Type*} [AddCommGroup Z] [Module F Z] [FiniteDimensional F Z]

/-- The pivot and any set of changed squares use disjoint dimensions. -/
lemma Pivot.changed_bound (hQ : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j)
    (B : LinearMap.BilinForm F Z) (S : A → Set F) (u : A → Z)
    (d : A) (hd : d ∈ R) (hu : Factor16.Valid B σ S (s.erase d) u)
    (U : Finset A) (hU : U ⊆ R.erase d)
    (hc : ∀ j ∈ U, B (u j) (u j) ≠ P.predict j j) :
    Fintype.card H + U.card ≤ finrank F Z := by
  let M := Matrix.of fun j k => σ (P.row j) (P.col k)
  let X := Matrix.of fun (j : U) k => σ j (P.col k)
  let Y := Matrix.of fun k (l : U) => σ (P.row k) l
  let G := Matrix.of fun (j l : U) => B (u j) (u l)
  have hrow (j : H) : P.row j ∈ s.erase d :=
    mem_erase.mpr ⟨fun h => P.row_out j (h.symm ▸ hd), P.row_mem j⟩
  have hcol (k : H) : P.col k ∈ s.erase d :=
    mem_erase.mpr ⟨fun h => P.col_out k (h.symm ▸ hd), P.col_mem k⟩
  have hr (j : U) : j.val ∈ R := (mem_erase.mp (hU j.property)).2
  have hmem (j : U) : j.val ∈ s.erase d :=
    mem_erase.mpr ⟨(mem_erase.mp (hU j.property)).1, P.subset (hr j)⟩
  let r : H ⊕ U → Z := Sum.elim (u ∘ P.row) (fun j => u j)
  let c : H ⊕ U → Z := Sum.elim (u ∘ P.col) (fun j => u j)
  have he : Matrix.of (fun j k => B (r j) (c k)) = fromBlocks M Y X G := by
    ext (j | j) (k | k)
    · exact hu.2 _ (hrow j) _ (hcol k) (P.separate j k)
    · exact hu.2 _ (hrow j) _ (hmem k) (fun h => P.row_out j (h.symm ▸ hr k))
    · exact hu.2 _ (hmem j) _ (hcol k) (fun h => P.col_out k (h ▸ hr j))
    · rfl
  have ho (j k : U) (hj : j ≠ k) : G j k = (X * P.inv * Y) j k := by
    have h : j.val ≠ k.val := fun e => hj (Subtype.ext e)
    exact (hu.2 _ (hmem j) _ (hmem k) h).trans (hQ _ (hr j) _ (hr k) h)
  have hall : (univ.filter fun j : U => G j j ≠ (X * P.inv * Y) j j) = univ :=
    filter_true_of_mem fun j _ => hc _ j.property
  have h := pairing_rank B r c
  rw [he, disjoint_minor M P.inv Y X G P.right_inv P.left_inv ho, hall, card_univ,
    Fintype.card_coe] at h
  exact h

end Pivot

section PairDimension

variable {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [FiniteDimensional K V]

omit [Fintype I] in
/-- After the inverse pivot has been absorbed into the second coordinate,
the pairs lie in W × W*. Symmetry embeds the kernel of their first
projection in the annihilator of its image. -/
lemma pair_dimension (x : I → V) (π : V →ₗ[K] W) (τ : V →ₗ[K] Dual K W)
    (hinj : Function.Injective (π.prod τ))
    (hspan : Submodule.span K (Set.range x) = ⊤)
    (hsym : ∀ i j, τ (x i) (π (x j)) = τ (x j) (π (x i))) :
    finrank K V ≤ finrank K W := by
  let Q : LinearMap.BilinForm K V := π.dualMap.comp τ
  have hQ : Q = Q.flip :=
    LinearMap.ext_on_range hspan fun i => LinearMap.ext_on_range hspan fun j => hsym i j
  have hann (v : LinearMap.ker π) :
      τ v ∈ (LinearMap.range π).dualAnnihilator := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨w, rfl⟩
    have he : τ v (π w) = τ w (π v) := congrArg (fun f : LinearMap.BilinForm K V =>
      f v w) hQ
    rw [he, LinearMap.mem_ker.mp v.property, map_zero]
  let f := LinearMap.codRestrict (LinearMap.range π).dualAnnihilator
    (τ.domRestrict (LinearMap.ker π)) hann
  have hf : Function.Injective f := by
    intro v w he
    apply Subtype.ext
    apply hinj
    exact Prod.ext ((LinearMap.mem_ker.mp v.property).trans
      (LinearMap.mem_ker.mp w.property).symm) (congrArg Subtype.val he)
  have hk := LinearMap.finrank_le_finrank_of_injective hf
  have hp := π.finrank_range_add_finrank_ker
  have hd := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range π)
  omega

end PairDimension

section Deletions

variable {A Z : Type*} [AddCommGroup Z] [Module K Z]

omit [Fintype I] in
/-- A dependence on agreeing rows restores the missing row and its square.
The induction keeps track of pairing with any candidate for that row. -/
lemma recover_deleted (x : I → V) (a : I → A) (L : A → Dual K V)
    (s : Finset A) (B : LinearMap.BilinForm K Z) (u : A → Z) (i : I) (T : Finset I)
    (hkeep : ∀ j ∉ T, a j ∈ s)
    (hrow : ∀ j ∉ T, ∀ k ∈ s, B (u (a j)) (u k) = L k (x j))
    (hsym : ∀ j ∉ T, L (a j) (x i) = L (a i) (x j))
    (hspan : x i ∈ Submodule.span K (x '' (↑T : Set I)ᶜ)) :
    ∃ v : Z, (∀ k ∈ s, B v (u k) = L k (x i)) ∧ B v v = L (a i) (x i) := by
  let pairs (y : V) (w : Z) := ∀ k ∈ s, B w (u k) = L k y
  have lift (y : V) (hy : y ∈ Submodule.span K (x '' (↑T : Set I)ᶜ)) :
      ∃ v : Z, pairs y v ∧ ∀ w : Z, pairs (x i) w → B w v = L (a i) y := by
    induction hy using Submodule.span_induction with
    | mem y h =>
      obtain ⟨j, hj, rfl⟩ := h
      exact ⟨u (a j), hrow j hj, fun _ hw => (hw _ (hkeep j hj)).trans (hsym j hj)⟩
    | zero => exact ⟨0, fun _ _ => by simp, fun _ _ => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨v, hv, hv'⟩ := hy
      obtain ⟨w, hw, hw'⟩ := hz
      refine ⟨v + w, fun k hk => ?_, fun t ht => ?_⟩
      · rw [map_add, LinearMap.add_apply, hv k hk, hw k hk, map_add]
      · rw [map_add, hv' t ht, hw' t ht, map_add]
    | smul c y _ hy =>
      obtain ⟨v, hv, hv'⟩ := hy
      refine ⟨c • v, fun k hk => ?_, fun t ht => ?_⟩
      · rw [map_smul, LinearMap.smul_apply, hv k hk, map_smul]
      · rw [map_smul, hv' t ht, map_smul]
  obtain ⟨v, hv, hv'⟩ := lift _ hspan
  exact ⟨v, hv, hv' v hv⟩

variable [DecidableEq A] {P : Type*} {Y : P → Type*}
    [∀ t, AddCommGroup (Y t)] [∀ t, Module K (Y t)]

/-- The labels a i are unforced. Their prescribed pairings are linear in
x i, and the predicted square L (a i) (x i) is allowed. If each deletion
has a realization with fewer than r changed unforced squares, failure of
the full instance yields separation. -/
theorem separated_of_deletions (x : I → V) (a : I → A) (ha : Function.Injective a)
    (L : A → Dual K V) (D : ∀ t, LinearMap.BilinForm K (Y t))
    (σ : A → A → K) (S : A → Set K) (s : Finset A) {r : ℕ}
    (hD : ∀ t, (D t).IsSymm) (hσ : ∀ i j, σ i j = σ j i) (hin : ∀ i, a i ∈ s)
    (hrow : ∀ i, ∀ k ∈ s, a i ≠ k → σ (a i) k = L k (x i))
    (hsq : ∀ i, L (a i) (x i) ∈ S (a i))
    (hfail : ¬ Factor16.Realizable D σ S s)
    (hdel : ∀ i, ∃ (t : P) (u : A → Y t), Factor16.Valid (D t) σ S (s.erase (a i)) u ∧
      (univ.filter fun j => j ≠ i ∧ D t (u (a j)) (u (a j)) ≠ L (a j) (x j)).card < r) :
    Separated K x r := by
  intro i
  obtain ⟨t, u, hu, hc⟩ := hdel i
  let C := univ.filter fun j => j ≠ i ∧ D t (u (a j)) (u (a j)) ≠ L (a j) (x j)
  let T := insert i C
  refine ⟨T, (card_insert_le i C).trans hc, fun hspan => ?_⟩
  have hne (j : I) (hj : j ∉ T) : j ≠ i := fun h => hj (mem_insert.mpr (Or.inl h))
  have hkeep (j : I) (hj : j ∉ T) : a j ∈ s.erase (a i) :=
    mem_erase.mpr ⟨ha.ne (hne j hj), hin j⟩
  have hfull (j : I) (hj : j ∉ T) (k : A) (hk : k ∈ s.erase (a i)) :
      D t (u (a j)) (u k) = L k (x j) := by
    by_cases h : a j = k
    · subst k
      by_contra hbad
      exact hj (mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, hne j hj, hbad⟩)))
    exact (hu.2 _ (hkeep j hj) k hk h).trans (hrow j k (mem_erase.mp hk).2 h)
  have hsym (j : I) (hj : j ∉ T) : L (a j) (x i) = L (a i) (x j) := by
    have h := ha.ne (hne j hj)
    rw [← hrow i _ (hin j) h.symm, ← hrow j _ (hin i) h, hσ]
  obtain ⟨v, hv, he⟩ := recover_deleted x a L _ (D t) u i T hkeep hfull hsym hspan
  apply hfail
  refine ⟨t, _, Factor16.restore (D t) (hD t) σ hσ S s (a i) u hu v ?_ ?_⟩
  · rw [he]
    exact hsq i
  · intro k hk
    obtain ⟨hne', hk'⟩ := mem_erase.mp hk
    exact (hv k hk).trans (hrow i k hk' hne'.symm).symm

end Deletions

section PivotSeparation

variable {F A H : Type} [Field F] [DecidableEq A] [Fintype H] [DecidableEq H]
    [Module F V] {σ : A → A → F} {s R : Finset A} (P : Pivot H σ s R)
    {M : Type*} {Y : M → Type*} [∀ t, AddCommGroup (Y t)] [∀ t, Module F (Y t)]
    [∀ t, FiniteDimensional F (Y t)]

/-- For a minimal failure, the disjoint pivot gives the separation
hypothesis of the stability theorem. The labels a i have allowed Schur
squares, and each label in T has a forbidden Schur square. -/
theorem Pivot.separated (hQ : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j)
    (x : I → V) (a : I → A) (ha : Function.Injective a) (hin : ∀ i, a i ∈ R)
    (L : A → Dual F V) (D : ∀ t, LinearMap.BilinForm F (Y t)) (S : A → Set F)
    (hD : ∀ t, (D t).IsSymm) (hσ : ∀ i j, σ i j = σ j i)
    (hrow : ∀ i, ∀ k ∈ s, a i ≠ k → σ (a i) k = L k (x i))
    (hdiag : ∀ i, P.predict (a i) (a i) = L (a i) (x i))
    (hsq : ∀ i, P.predict (a i) (a i) ∈ S (a i))
    (T : Finset A) (hT : T ⊆ R) (hforced : ∀ j ∈ T, P.predict j j ∉ S j)
    {m r : ℕ} (hr : Fintype.card H + T.card + r = m + 1)
    (hdim : ∀ t, finrank F (Y t) ≤ m)
    (hfail : ¬ Factor16.Realizable D σ S s)
    (hdel : ∀ i, Factor16.Realizable D σ S (s.erase (a i))) :
    Separated F x r := by
  have hfree (i : I) : a i ∉ T := fun h => hforced _ h (hsq i)
  refine separated_of_deletions x a ha L D σ S s hD hσ (fun i => P.subset (hin i))
    hrow (fun i => hdiag i ▸ hsq i) hfail ?_
  intro i
  obtain ⟨t, u, hu⟩ := hdel i
  refine ⟨t, u, hu, ?_⟩
  let C := univ.filter fun j => j ≠ i ∧ D t (u (a j)) (u (a j)) ≠ L (a j) (x j)
  let U := T ∪ C.image a
  have hU : U ⊆ R.erase (a i) := by
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact mem_erase.mpr ⟨fun e => hfree i (e ▸ h), hT h⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨ha.ne (mem_filter.mp hk).2.1, hin k⟩
  have hc (j : A) (hj : j ∈ U) : D t (u j) (u j) ≠ P.predict j j := by
    rcases mem_union.mp hj with h | h
    · have hk : j ∈ s.erase (a i) :=
        mem_erase.mpr ⟨(mem_erase.mp (hU hj)).1, P.subset (hT h)⟩
      exact fun e => hforced j h (e ▸ hu.1 j hk)
    · obtain ⟨k, hk, rfl⟩ := mem_image.mp h
      rw [hdiag]
      exact (mem_filter.mp hk).2.2
  have hdisj : Disjoint T (C.image a) := by
    apply disjoint_left.mpr
    intro j hj h
    obtain ⟨k, _, rfl⟩ := mem_image.mp h
    exact hfree k hj
  have hb := (P.changed_bound hQ (D t) S u (a i) (hin i) hu U hU hc).trans (hdim t)
  rw [show U = T ∪ C.image a from rfl, card_union_of_disjoint hdisj,
    card_image_of_injective C ha] at hb
  change C.card < r
  omega

namespace Pivot

/-- The second coordinate is transformed by the inverse pivot so that
evaluation at the first coordinate gives the predicted pairing. -/
def covector (i : A) : Dual F (H → F) :=
  let Y := Matrix.of fun j k => σ (P.row j) k
  { toFun := fun v => dotProduct v ((P.inv * Y).col i)
    map_add' := fun u v => add_dotProduct u v _
    map_smul' := fun c v => smul_dotProduct c v _ }

/-- The prescribed row on the pivot columns, paired with the transformed column. -/
def pair (i : A) : (H → F) × Dual F (H → F) :=
  (fun j => σ i (P.col j), P.covector i)

omit [DecidableEq A] in
lemma eval_pair (i j : A) : (P.pair j).2 (P.pair i).1 = P.predict i j := by
  rw [predict, Matrix.mul_assoc]
  rfl

omit [DecidableEq A] in
lemma eval_row (i : A) (k : H) :
    (P.pair i).2 (fun j => σ (P.row k) (P.col j)) = σ (P.row k) i := by
  let Y := Matrix.of fun j l => σ (P.row j) l
  let M := Matrix.of fun j l => σ (P.row j) (P.col l)
  change (M * (P.inv * Y)) k i = _
  rw [← Matrix.mul_assoc, show M * P.inv = 1 from P.right_inv, Matrix.one_mul]
  rfl

variable (a : I → A)

/-- The space on which the separating functionals act. -/
def space := Submodule.span F (Set.range (P.pair ∘ a))

/-- The pair at an unforced index, regarded as a vector in the span. -/
def label (i : I) : P.space a :=
  ⟨P.pair (a i), Submodule.subset_span ⟨i, rfl⟩⟩

omit [Fintype I] [DecidableEq A] in
lemma dimension (hQ : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j)
    (hσ : ∀ i j, σ i j = σ j i) (hin : ∀ i, a i ∈ R) :
    finrank F (P.space a) ≤ Fintype.card H := by
  let π := (LinearMap.fst F (H → F) (Dual F (H → F))).domRestrict (P.space a)
  let τ := (LinearMap.snd F (H → F) (Dual F (H → F))).domRestrict (P.space a)
  rw [← Module.finrank_pi F]
  refine pair_dimension (P.label a) π τ (fun _ _ h => Subtype.ext h) ?_ ?_
  · apply Submodule.map_injective_of_injective (P.space a).subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_subtype_top]
    rfl
  · intro i j
    change (P.pair (a i)).2 (P.pair (a j)).1 = (P.pair (a j)).2 (P.pair (a i)).1
    rw [eval_pair, eval_pair]
    by_cases h : a i = a j
    · rw [h]
    rw [← hQ _ (hin j) _ (hin i) (Ne.symm h), ← hQ _ (hin i) _ (hin j) h, hσ]

omit [Fintype I] [DecidableEq A] in
/-- All prescribed entries of an unforced row are linear in its pair.
On a pivot row use evaluation on the corresponding row of the pivot. -/
lemma linear_rows (hQ : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j)
    (hσ : ∀ i j, σ i j = σ j i) (hin : ∀ i, a i ∈ R)
    (hcover : ∀ k ∈ s, k ∈ R ∨ k ∈ Set.range P.row ∨ k ∈ Set.range P.col) :
    ∃ L : A → Dual F (P.space a),
      (∀ i, ∀ k ∈ s, a i ≠ k → σ (a i) k = L k (P.label a i)) ∧
      ∀ i, P.predict (a i) (a i) = L (a i) (P.label a i) := by
  let π := (LinearMap.fst F (H → F) (Dual F (H → F))).domRestrict (P.space a)
  let τ := (LinearMap.snd F (H → F) (Dual F (H → F))).domRestrict (P.space a)
  have exists_L (k : A) : ∃ f : Dual F (P.space a),
      (∀ i, k ∈ s → a i ≠ k → σ (a i) k = f (P.label a i)) ∧
      ∀ i, a i = k → P.predict (a i) k = f (P.label a i) := by
    by_cases hr : k ∈ R
    · exact ⟨(P.pair k).2.comp π, fun i _ h => (hQ _ (hin i) _ hr h).trans
        (P.eval_pair _ _).symm, fun i _ => (P.eval_pair (a i) k).symm⟩
    have hne (i : I) (h : a i = k) : False := hr (h ▸ hin i)
    by_cases hs : k ∈ s
    · rcases (hcover k hs).resolve_left hr with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · let z := fun l => σ (P.row j) (P.col l)
        exact ⟨(Dual.eval F (H → F) z).comp τ,
          fun i _ _ => (hσ _ _).trans (P.eval_row (a i) j).symm,
          fun i h => (hne i h).elim⟩
      · exact ⟨(LinearMap.proj j).comp π, fun _ _ _ => rfl, fun i h => (hne i h).elim⟩
    · exact ⟨0, fun _ h => (hs h).elim, fun i h => (hne i h).elim⟩
  choose L hrow hdiag using exists_L
  exact ⟨L, fun i k => hrow k i, fun i => hdiag _ i rfl⟩

/-- For the actual pivot pairs, the only inputs are the pivot, its
maximality condition on R, and the realization and deletion hypotheses. -/
theorem pair_separation (hQ : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → σ i j = P.predict i j)
    (ha : Function.Injective a) (hin : ∀ i, a i ∈ R)
    (hcover : ∀ k ∈ s, k ∈ R ∨ k ∈ Set.range P.row ∨ k ∈ Set.range P.col)
    (D : ∀ t, LinearMap.BilinForm F (Y t)) (S : A → Set F)
    (hD : ∀ t, (D t).IsSymm) (hσ : ∀ i j, σ i j = σ j i)
    (hsq : ∀ i, P.predict (a i) (a i) ∈ S (a i))
    (T : Finset A) (hT : T ⊆ R) (hforced : ∀ j ∈ T, P.predict j j ∉ S j)
    {m r : ℕ} (hr : Fintype.card H + T.card + r = m + 1)
    (hdim : ∀ t, finrank F (Y t) ≤ m)
    (hfail : ¬ Factor16.Realizable D σ S s)
    (hdel : ∀ i, Factor16.Realizable D σ S (s.erase (a i))) :
    Separated F (P.label a) r := by
  obtain ⟨L, hrow, hdiag⟩ := P.linear_rows a hQ hσ hin hcover
  exact P.separated hQ _ a ha hin L D S hD hσ hrow hdiag hsq T hT hforced
    hr hdim hfail hdel

end Pivot

end PivotSeparation

/-- Choosing a basis from the separating functionals preserves coverage. -/
theorem independent_cover (x : I → V) {r : ℕ} (hx : Separated K x r) :
    ∃ (p : ℕ) (f : Fin p → Dual K V), LinearIndependent K f ∧
      (∀ j, (support x (f j)).card ≤ r) ∧ ∀ i, ∃ j, f j (x i) ≠ 0 := by
  have sep (i : I) : ∃ f : Dual K V, f (x i) ≠ 0 ∧ (support x f).card ≤ r := by
    obtain ⟨T, ht, hi⟩ := hx i
    obtain ⟨f, hne, hk⟩ := Submodule.exists_le_ker_of_notMem hi
    refine ⟨f, hne, (card_le_card ?_).trans ht⟩
    intro j hj
    by_contra h
    exact (mem_filter.mp hj).2 (LinearMap.mem_ker.mp
      (hk (Submodule.subset_span ⟨j, h, rfl⟩)))
  choose φ hn hs using sep
  obtain ⟨A, a, ha, hspan, hli⟩ := exists_linearIndependent' K φ
  letI := Fintype.ofInjective a ha
  let e := (Fintype.equivFin A).symm
  refine ⟨_, _, hli.comp e e.injective, fun j => hs (a (e j)), ?_⟩
  intro i
  have h : ∃ j, (φ ∘ a) j (x i) ≠ 0 := by
    by_contra! hz
    have hv : x i ∈ (Submodule.span K (Set.range (φ ∘ a))).dualCoannihilator := by
      rw [← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
      rintro _ ⟨j, rfl⟩
      exact hz j
    rw [hspan] at hv
    exact hn i ((Submodule.mem_dualCoannihilator _).mp hv _ (Submodule.subset_span ⟨i, rfl⟩))
  obtain ⟨j, hj⟩ := h
  obtain ⟨k, hk⟩ := e.surjective j
  exact ⟨k, by simpa only [Function.comp_apply, hk] using hj⟩

/-- Each label costs one incidence. A mixed label costs at least two. -/
theorem incidence_bound (x : I → V) (f : J → Dual K V) {r : ℕ}
    (hs : ∀ j, (support x (f j)).card ≤ r) (hc : ∀ i, ∃ j, f j (x i) ≠ 0) :
    Fintype.card I + (mixed x f).card ≤ Fintype.card J * r := by
  calc
    _ = ∑ i, (1 + if 1 < (active f (x i)).card then 1 else 0 : ℕ) := by
      simp [mixed, sum_add_distrib, sum_boole]
    _ ≤ ∑ i, (active f (x i)).card := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨j, hj⟩ := hc i
      have h : 0 < (active f (x i)).card :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      split <;> omega
    _ = ∑ j, (support x (f j)).card := by
      simp only [active, support, card_filter]
      rw [sum_comm]
    _ ≤ ∑ _j : J, r := sum_le_sum fun j _ => hs j
    _ = _ := by simp

/-- On removing one functional, only its own coordinate line is left uncovered. -/
theorem one_coordinate [DecidableEq J] (x : I → V) (f : J → Dual K V) {r : ℕ}
    (hs : ∀ j, (support x (f j)).card ≤ r) (hc : ∀ i, ∃ j, f j (x i) ≠ 0) (j : J) :
    Fintype.card I ≤ (univ.filter fun i => active f (x i) = {j}).card +
      (Fintype.card J - 1) * r := by
  let S := univ.filter fun i => active f (x i) = {j}
  let T := (univ.erase j).biUnion fun k => support x (f k)
  have hT : T.card ≤ (Fintype.card J - 1) * r := by
    simpa only [card_erase_of_mem (mem_univ j), card_univ] using
      card_biUnion_le_card_mul (univ.erase j) (fun k => support x (f k)) r (fun k _ => hs k)
  have hcover : univ ⊆ S ∪ T := by
    intro i _
    by_cases ht : i ∈ T
    · exact mem_union.mpr (Or.inr ht)
    have huniq (k : J) (hk : f k (x i) ≠ 0) : k = j := by
      by_contra h
      exact ht (mem_biUnion.mpr
        ⟨k, mem_erase.mpr ⟨h, mem_univ _⟩, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    obtain ⟨k, hk⟩ := hc i
    ext l
    simp only [active, mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨huniq l, fun h => by rw [h, ← huniq k hk]; exact hk⟩
  rw [← card_univ]
  exact (card_le_card hcover).trans ((card_union_le S T).trans (Nat.add_le_add_left hT _))

/-- The quadratic bound at a pivot of size h, with b forced labels. -/
lemma cutoff_budget {m h b r : ℕ} (hh : 1 ≤ h) (hr : h + b + r = m + 1) :
    2 * h + b + h * r + (h - 1) * b ≤ FactorSharp16.cutoff m := by
  rw [FactorSharp16.cutoff, Nat.le_div_iff_mul_le (by decide), ← Int.ofNat_le]
  have he := congrArg (fun d => Int.ofNat (h * d)) hr
  push_cast [Int.ofNat_sub hh] at he ⊢
  nlinarith [sq_nonneg ((m : ℤ) + 3 - 2 * h)]

variable [FiniteDimensional K V]

/-- A family of p independent functionals loses exactly dim V − p dimensions. -/
lemma coordinate_dimension (f : J → Dual K V) (hi : LinearIndependent K f) :
    Fintype.card J + finrank K (LinearMap.ker (LinearMap.pi f)) = finrank K V := by
  have hk : LinearMap.ker (LinearMap.pi f) =
      (Submodule.span K (Set.range f)).dualCoannihilator := by
    ext v
    rw [LinearMap.mem_ker, ← SetLike.mem_coe, Submodule.coe_dualCoannihilator_span]
    simp [funext_iff]
  rw [hk, ← finrank_span_eq_card hi]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

/-- The dimension shortfall and the mixed labels are charged to the
same deficit. Here b counts forced labels and I indexes the unforced ones. -/
theorem stability (x : I → V) {m h b r ε : ℕ}
    (hh : 1 ≤ h) (hr : h + b + r = m + 1)
    (hn : FactorSharp16.cutoff m ≤ 2 * h + b + Fintype.card I + ε)
    (hv : finrank K V ≤ h) (hx : Separated K x r) :
    ∃ (p : ℕ) (f : Fin p → Dual K V), LinearIndependent K f ∧
      (∀ j, (support x (f j)).card ≤ r) ∧ (∀ i, ∃ j, f j (x i) ≠ 0) ∧
      p ≤ h ∧ (mixed x f).card + (h - p) * r + (h - 1) * b ≤ ε ∧
      finrank K (LinearMap.ker (LinearMap.pi f)) ≤ h - p ∧
      (∀ j, r ≤ (univ.filter fun i => active f (x i) = {j}).card + ε) ∧
      (ε < r → p = h ∧ Function.Bijective (LinearMap.pi f)) := by
  obtain ⟨p, f, hi, hs, hc⟩ := independent_cover x hx
  have hdim := coordinate_dimension f hi
  rw [Fintype.card_fin] at hdim
  have hp : p ≤ h := by omega
  have hcount := incidence_bound x f hs hc
  rw [Fintype.card_fin] at hcount
  have hsz := cutoff_budget hh hr
  have he : (h - p) * r + p * r = h * r := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hp]
  have hgap : (mixed x f).card + (h - p) * r + (h - 1) * b ≤ ε := by omega
  refine ⟨p, f, hi, hs, hc, hp, hgap, by omega, ?_, ?_⟩
  · intro j
    have hsingle := one_coordinate x f hs hc j
    rw [Fintype.card_fin] at hsingle
    have hstep : (p - 1) * r + r = p * r := by
      rw [← Nat.succ_mul]
      exact congrArg (fun d => d * r) (Nat.sub_add_cancel (Fin.pos j))
    omega
  · intro ht
    have heq : p = h := by
      by_contra hne
      have ha := Nat.mul_le_mul_right r (show 1 ≤ h - p by omega)
      omega
    have hker : finrank K (LinearMap.ker (LinearMap.pi f)) = 0 := by omega
    have hinj := LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker)
    have hd : finrank K V = finrank K (Fin p → K) := by
      rw [Module.finrank_pi, Fintype.card_fin]
      omega
    exact ⟨heq, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

omit [FiniteDimensional K V] in
/-- The inverse of the coordinate map takes the coordinate axes to the
lines of a basis. We exclude the origin in counting the labels on a line. -/
lemma coordinate_lines [DecidableEq J] (f : J → Dual K V)
    (hf : Function.Bijective (LinearMap.pi f)) :
    ∃ w : Basis J K V, ∀ (v : V) (j : J),
      active f v = {j} ↔ ∃ c : K, c ≠ 0 ∧ v = c • w j := by
  let e := LinearEquiv.ofBijective (LinearMap.pi f) hf
  let w := (Pi.basisFun K J).map e.symm
  have hw (j k : J) : f k (w j) = if k = j then 1 else 0 := by
    change e (w j) k = _
    rw [show w j = e.symm ((Pi.basisFun K J) j) from Basis.map_apply _ _ _,
      e.apply_symm_apply, Pi.basisFun_apply, Pi.single_apply]
  refine ⟨w, fun v j => ?_⟩
  constructor
  · intro ha
    have hj : f j v ≠ 0 := (mem_filter.mp (show j ∈ active f v by
      rw [ha]
      exact mem_singleton_self j)).2
    refine ⟨_, hj, e.injective ?_⟩
    funext k
    change f k v = f k (f j v • w j)
    rw [map_smul, smul_eq_mul, hw]
    by_cases hkj : k = j
    · simp [hkj]
    · have hz : f k v = 0 := by
        by_contra hn
        have hmem : k ∈ active f v := mem_filter.mpr ⟨mem_univ _, hn⟩
        rw [ha] at hmem
        exact hkj (mem_singleton.mp hmem)
      simp [hkj, hz]
  · rintro ⟨c, hc, rfl⟩
    ext k
    by_cases hkj : k = j <;> simp [active, hw, hkj, hc]

/-- Below the first dimension loss, all but at most ε labels lie on the
lines of a basis. Each line contains between r − ε and r labels. -/
theorem independent_lines (x : I → V) {m h b r ε : ℕ}
    (hh : 1 ≤ h) (hr : h + b + r = m + 1)
    (hn : FactorSharp16.cutoff m ≤ 2 * h + b + Fintype.card I + ε)
    (hv : finrank K V ≤ h) (hx : Separated K x r) (ht : ε < r) :
    ∃ (w : Basis (Fin h) K V) (S : Finset I), S.card + (h - 1) * b ≤ ε ∧
      (∀ i, i ∉ S → ∃ (j : Fin h) (c : K), c ≠ 0 ∧ x i = c • w j) ∧
      ∀ j, let T := univ.filter fun i => ∃ c : K, c ≠ 0 ∧ x i = c • w j
           T.card ≤ r ∧ r ≤ T.card + ε := by
  obtain ⟨p, f, _, hs, hc, _, hgap, _, hline, hbij⟩ := stability x hh hr hn hv hx
  obtain ⟨heq, hb⟩ := hbij ht
  subst p
  obtain ⟨w, hw⟩ := coordinate_lines f hb
  refine ⟨w, mixed x f, by omega, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj⟩ := hc i
    have hpos : 0 < (active f (x i)).card :=
      card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
    have hle : ¬ 1 < (active f (x i)).card :=
      fun hgt => hi (mem_filter.mpr ⟨mem_univ _, hgt⟩)
    obtain ⟨k, hk⟩ := card_eq_one.mp (show (active f (x i)).card = 1 by omega)
    exact ⟨k, (hw (x i) k).mp hk⟩
  · intro j
    dsimp only
    simp_rw [← hw]
    refine ⟨(card_le_card ?_).trans (hs j), hline j⟩
    intro i hi
    have ha := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (show j ∈ active f (x i) by
      rw [ha]
      exact mem_singleton_self j)).2⟩

namespace Pivot

variable {F A H : Type} [Field F] [DecidableEq A] [Fintype H] [DecidableEq H]
    {σ : A → A → F} {s R : Finset A} (P : Pivot H σ s R)
    {M : Type*} {Y : M → Type*} [∀ t, AddCommGroup (Y t)] [∀ t, Module F (Y t)]
    [∀ t, FiniteDimensional F (Y t)]

/-- Counting the two pivot lists, the forced set T, and the unforced labels. -/
lemma count_labels (T : Finset A) (a : I → A)
    (hcover : ∀ k ∈ s, k ∈ R ∨ k ∈ Set.range P.row ∨ k ∈ Set.range P.col)
    (hpart : ∀ k ∈ R, k ∈ T ∨ k ∈ Set.range a) :
    s.card ≤ 2 * Fintype.card H + T.card + Fintype.card I := by
  let U := univ.image P.row
  let W := univ.image P.col
  let X := univ.image a
  have hc : s ⊆ U ∪ W ∪ T ∪ X := by
    intro k hk
    simp only [U, W, X, mem_union, mem_image, mem_univ, true_and]
    rcases hcover k hk with h | h | h
    · rcases hpart k h with ht | hx
      · exact Or.inl (Or.inr ht)
      · exact Or.inr hx
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
  have hU : U.card ≤ Fintype.card H := card_image_le.trans (le_of_eq card_univ)
  have hW : W.card ≤ Fintype.card H := card_image_le.trans (le_of_eq card_univ)
  have hX : X.card ≤ Fintype.card I := card_image_le.trans (le_of_eq card_univ)
  have h₁ := card_union_le U W
  have h₂ := card_union_le (U ∪ W) T
  have h₃ := (card_le_card hc).trans (card_union_le (U ∪ W ∪ T) X)
  omega

/-- Stability for the pivot pairs of a failed instance. Only deletions of
unforced labels need to be realizable. The bound holds for any ε with
|s| + ε at least the cutoff. -/
theorem near_equality
    (hm : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → (P.border i j).rank ≤ Fintype.card H)
    (a : I → A) (ha : Function.Injective a) (hin : ∀ i, a i ∈ R)
    (hcover : ∀ k ∈ s, k ∈ R ∨ k ∈ Set.range P.row ∨ k ∈ Set.range P.col)
    (D : ∀ t, LinearMap.BilinForm F (Y t)) (S : A → Set F)
    (hD : ∀ t, (D t).IsSymm) (hσ : ∀ i j, σ i j = σ j i)
    (hsq : ∀ i, P.predict (a i) (a i) ∈ S (a i))
    (T : Finset A) (hT : T ⊆ R) (hforced : ∀ j ∈ T, P.predict j j ∉ S j)
    (hpart : ∀ k ∈ R, k ∈ T ∨ k ∈ Set.range a)
    {m r ε : ℕ} (hh : 1 ≤ Fintype.card H) (hr : Fintype.card H + T.card + r = m + 1)
    (hn : FactorSharp16.cutoff m ≤ s.card + ε) (hdim : ∀ t, finrank F (Y t) ≤ m)
    (hfail : ¬ Factor16.Realizable D σ S s)
    (hdel : ∀ i, Factor16.Realizable D σ S (s.erase (a i))) :
    let h := Fintype.card H
    let x := P.label a
    (∃ (p : ℕ) (f : Fin p → Dual F (P.space a)), LinearIndependent F f ∧
      (∀ j, (support x (f j)).card ≤ r) ∧ (∀ i, ∃ j, f j (x i) ≠ 0) ∧
      p ≤ h ∧ (mixed x f).card + (h - p) * r + (h - 1) * T.card ≤ ε ∧
      (ε < r → p = h ∧ Function.Bijective (LinearMap.pi f))) ∧
    (ε < r → ∃ (w : Basis (Fin h) F (P.space a)) (E : Finset I),
      E.card + (h - 1) * T.card ≤ ε ∧
      (∀ i, i ∉ E → ∃ (j : Fin h) (c : F), c ≠ 0 ∧ x i = c • w j) ∧
      ∀ j, let U := univ.filter fun i => ∃ c : F, c ≠ 0 ∧ x i = c • w j
           U.card ≤ r ∧ r ≤ U.card + ε) := by
  have hQ := P.predict_of_maximal hm
  have hn' := hn.trans (Nat.add_le_add_right (P.count_labels T a hcover hpart) ε)
  have hv := P.dimension a hQ hσ hin
  have hx := P.pair_separation a hQ ha hin hcover D S hD hσ hsq T hT hforced hr hdim hfail hdel
  obtain ⟨p, f, hi, hs, hc, hp, hgap, _, _, hb⟩ := stability (P.label a) hh hr hn' hv hx
  exact ⟨⟨p, f, hi, hs, hc, hp, hgap, hb⟩, independent_lines (P.label a) hh hr hn' hv hx⟩

end Pivot

end
end FactorStability
