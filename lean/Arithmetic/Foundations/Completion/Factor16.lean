import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.Linarith

/-!
# The dimension saved by a missing label

Theorem small_failure proves the upper bound over an arbitrary field.
A realization uses any one of a family of symmetric bilinear forms and
must meet separate constraints on the squares. Every failure has a
restriction of size at most floor((m+3)^2 / 4), where m bounds all
ambient dimensions. The proof includes normalization and the passage
from a minimal failure to the general statement.
-/

namespace Factor16

open Module LinearMap
variable {F V W Z E : Type*} [Field F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup Z] [Module F Z] [AddCommGroup E] [Module F E]

/-- Independent functionals vanishing on an injective image take up
at most the codimension of that image. -/
lemma count_equations [FiniteDimensional F W]
    (e : V →ₗ[F] W) (q : E →ₗ[F] Dual F W)
    (he : Function.Injective e) (hq : Function.Injective q)
    (h : ∀ r v, q r (e v) = 0) :
    finrank F V + finrank F E ≤ finrank F W := by
  have hsub : range q ≤ (range e).dualAnnihilator := by
    rintro _ ⟨r, rfl⟩
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨v, rfl⟩
    exact h r v
  have := Submodule.finrank_mono hsub
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq (range e)
  rw [← finrank_range_of_inj he, ← finrank_range_of_inj hq]
  omega

variable (B : LinearMap.BilinForm F V) (C : LinearMap.BilinForm F Z) (v : Z)

/-- The old vector and its prescribed pairing with the distinguished index. -/
def label : V × Z →ₗ[F] V × F :=
  (fst F V Z).prod ((C v).comp (snd F V Z))

/-- Place the span of the compared pairs inside a product with the
space of permitted labels. -/
def lift (L : Submodule F (V × Z)) (A : Submodule F (V × F))
    (h : L.map (label C v) ≤ A) : L →ₗ[F] A × Z :=
  (((label C v).domRestrict L).codRestrict A
    (fun x => h ⟨x.val, x.property, rfl⟩)).prod ((snd F V Z).domRestrict L)

lemma lift_inj (L : Submodule F (V × Z)) (A : Submodule F (V × F))
    (h : L.map (label C v) ≤ A) : Function.Injective (lift C v L A h) := by
  intro x y hxy
  have h₁ := congrArg (fun p : A × Z => p.1.val.1) hxy
  have h₂ := congrArg Prod.snd hxy
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- The equations for the radical and the distinguished index. -/
def eqns (R : Submodule F (V × Z)) (A : Submodule F (V × F)) :
    (R × F) →ₗ[F] Dual F (A × Z) :=
  mk₂ F (fun r p =>
    B r.1.val.1 p.1.val.1 - C r.1.val.2 p.2 - r.2 * (p.1.val.2 - C v p.2))
    (by
      intro x y p
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
        add_apply, add_mul, add_sub_add_comm])
    (by
      intro a x p
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
        map_smul, smul_apply, smul_eq_mul, mul_assoc, mul_sub])
    (by
      intro x p q
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add,
        add_sub_add_comm, mul_add])
    (by
      intro a x p
      simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
        map_smul, smul_eq_mul, mul_sub, mul_left_comm x.2 a])

/-- A linear dependence would give a radical pair aligned with the
distinguished new vector, including the missing prescribed pairing. -/
lemma eqns_inj (R : Submodule F (V × Z)) (A : Submodule F (V × F))
    (w : V × F) (hw : w ∈ A)
    (hC : ∀ y, (∀ z, C y z = 0) → y = 0)
    (hmiss : ∀ (r : R) (a : F),
      r.val.2 = a • v → B r.val.1 w.1 = a * w.2 → r = 0 ∧ a = 0) :
    Function.Injective (eqns B C v R A) := by
  apply ker_eq_bot.mp
  apply ker_eq_bot'.mpr
  rintro ⟨r, a⟩ h
  have hy : r.val.2 = a • v := by
    apply sub_eq_zero.mp
    apply hC
    intro z
    have hzero := congrArg (fun g : Dual F (A × Z) => g (0,z)) h
    change B r.val.1 0 - C r.val.2 z - a * (0 - C v z) = 0 at hzero
    simp only [map_zero, zero_sub, mul_neg, sub_neg_eq_add,
      neg_add_eq_zero] at hzero
    rw [map_sub, sub_apply, map_smul, smul_apply, smul_eq_mul, sub_eq_zero]
    exact hzero
  have hw' := congrArg (fun g : Dual F (A × Z) => g (⟨w,hw⟩,0)) h
  change B r.val.1 w.1 - C r.val.2 0 - a * (w.2 - C v 0) = 0 at hw'
  simp only [map_zero, sub_zero, sub_eq_zero] at hw'
  obtain ⟨hr, ha⟩ := hmiss r a hy hw'
  exact Prod.ext hr ha

variable [FiniteDimensional F V] [FiniteDimensional F Z]

/-- The dimension bound on newly covered vectors other than the deleted
index. Here R is the radical, X the span of newly covered pairs and
U the intersection of the earlier projected radicals. -/
theorem new_coverage (R X : Submodule F (V × Z)) (U : Submodule F (V × F))
    (w : V × F) (hw : w ∈ U)
    (hC : ∀ y, (∀ z, C y z = 0) → y = 0)
    (hmiss : ∀ (r : R) (a : F),
      r.val.2 = a • v → B r.val.1 w.1 = a * w.2 → r = 0 ∧ a = 0)
    (hdis : Disjoint X R)
    (hU : X.map (label C v) ≤ U)
    (horth : ∀ r ∈ R, ∀ p ∈ X ⊔ R, B r.1 p.1 = C r.2 p.2) :
    finrank F X + finrank F R + 1 + finrank F (U ⊓ R.map (label C v) : Submodule F (V × F)) ≤
      finrank F Z + finrank F U := by
  let A := U ⊔ R.map (label C v)
  have hmap : (X ⊔ R).map (label C v) ≤ A := by
    rw [Submodule.map_sup]
    exact sup_le_sup hU le_rfl
  have hvan : ∀ r p, eqns B C v R A r (lift C v (X ⊔ R) A hmap p) = 0 := by
    rintro ⟨r,a⟩ p
    change B r.val.1 p.val.1 - C r.val.2 p.val.2 - a * (C v p.val.2 - C v p.val.2) = 0
    rw [horth _ r.property _ p.property, sub_self, sub_self, mul_zero, sub_zero]
  have bound := count_equations _ _ (lift_inj C v (X ⊔ R) A hmap)
    (eqns_inj B C v R A w (Submodule.mem_sup_left hw) hC hmiss) hvan
  rw [finrank_prod, finrank_self, finrank_prod] at bound
  have dim := X.finrank_sup_add_finrank_inf_eq R
  rw [hdis.eq_bot, finrank_bot] at dim
  have := Submodule.finrank_map_le (label C v) R
  have := U.finrank_sup_add_finrank_inf_eq (R.map (label C v))
  unfold A at bound
  omega

omit [FiniteDimensional F V] [FiniteDimensional F Z] in
/-- Derive the nondependence criterion from spanning and the impossibility
of restoring the distinguished index in the old form. -/
lemma no_dependence {J : Type*} (u : J → V) (z : J → Z)
    (R : Submodule F (V × Z)) (w : V × F)
    (hself : ∀ r ∈ R, B r.1 r.1 = C r.2 r.2)
    (hcompare : ∀ r ∈ R, ∀ j, B r.1 (u j) = C r.2 (z j))
    (hspan : ∀ x, B x w.1 = 0 → (∀ j, B x (u j) = 0) → x = 0)
    (hfail : ∀ x, B x x = C v v → B x w.1 = w.2 →
      (∀ j, B x (u j) = C v (z j)) → False) :
    ∀ (r : R) (a : F), r.val.2 = a • v → B r.val.1 w.1 = a * w.2 →
      r = 0 ∧ a = 0 := by
  intro r a hy hx
  by_cases ha : a = 0
  · subst a
    rw [zero_smul] at hy
    rw [zero_mul] at hx
    refine ⟨Subtype.ext (Prod.ext (hspan _ hx ?_) hy), rfl⟩
    intro j
    rw [hcompare _ r.property, hy, map_zero, zero_apply]
  · have hr := R.smul_mem a⁻¹ r.property
    have hs : (a⁻¹ • r.val).2 = v := by
      rw [Prod.smul_snd, hy, inv_smul_smul₀ ha]
    exfalso
    apply hfail (a⁻¹ • r.val).1
    · rw [hself _ hr, hs]
    · rw [Prod.smul_fst, map_smul, smul_apply, smul_eq_mul, hx, inv_mul_cancel_left₀ ha]
    · intro j
      rw [hcompare _ hr, hs]

/-- The first charge counts all covered labels at once. Both copies of
the radical dimension appear, once in the span and once in its annihilator. -/
theorem first_coverage (R X : Submodule F (V × Z))
    (hB : ∀ x, (∀ u, B x u = 0) → x = 0)
    (hC : ∀ y, (∀ z, C y z = 0) → y = 0)
    (hdis : Disjoint X R)
    (horth : ∀ r ∈ R, ∀ p ∈ X ⊔ R, B r.1 p.1 = C r.2 p.2) :
    finrank F X + 2 * finrank F R ≤ finrank F V + finrank F Z := by
  let q : R →ₗ[F] Dual F (V × Z) := mk₂ F
    (fun r p => B r.val.1 p.1 - C r.val.2 p.2)
    (by intro x y p; simp only [Submodule.coe_add, Prod.fst_add, Prod.snd_add,
      map_add, add_apply, add_sub_add_comm])
    (by intro a x p; simp only [Submodule.coe_smul_of_tower, Prod.smul_fst,
      Prod.smul_snd, map_smul, smul_apply, smul_sub])
    (by intro x p p'; simp only [Prod.fst_add, Prod.snd_add, map_add, add_sub_add_comm])
    (by intro a x p; simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub])
  have hq : Function.Injective q := by
    apply ker_eq_bot.mp
    apply ker_eq_bot'.mpr
    intro r hr
    apply Subtype.ext
    apply Prod.ext
    · apply hB
      intro u
      have := congrArg (fun f : Dual F (V × Z) => f (u,0)) hr
      change B r.val.1 u - C r.val.2 0 = 0 at this
      simpa only [map_zero, sub_zero] using this
    · apply hC
      intro z
      have := congrArg (fun f : Dual F (V × Z) => f (0,z)) hr
      change B r.val.1 0 - C r.val.2 z = 0 at this
      simpa only [map_zero, zero_sub, neg_eq_zero] using this
  have bound := count_equations _ _ (X ⊔ R).injective_subtype hq
    (fun r p => sub_eq_zero.mpr (horth _ r.property _ p.property))
  rw [finrank_prod] at bound
  have dim := X.finrank_sup_add_finrank_inf_eq R
  rw [hdis.eq_bot, finrank_bot] at dim
  omega

section Summation
variable {I : Type*} [FiniteDimensional F W]

/-- After the first deletion choose any remaining label each time.
Each step intersects the current space with one more projected radical.
The charge pays for at least one dimension of the strict drop. -/
theorem remaining (w : I → W) (A : I → Submodule F W)
    (b : ℕ) (s : Finset I) (U : Submodule F W)
    (hin : ∀ j ∈ s, w j ∈ U)
    (hmiss : ∀ i ∈ s, w i ∉ A i)
    (hstep : ∀ i ∈ s, ∀ T : Finset I, T ⊆ s → ∀ Y : Submodule F W,
      w i ∈ Y → (∀ j ∈ T, w j ∈ Y ∧ w j ∉ A i) →
      T.card + finrank F (Y ⊓ A i : Submodule F W) ≤ b + finrank F Y) :
    s.card ≤ (b+1) * finrank F U := by
  classical
  induction s using Finset.strongInductionOn generalizing U with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨i, hi⟩ := h
      let t := s.filter (fun j => w j ∈ A i)
      have hsmall : t ⊂ s := Finset.filter_ssubset.mpr ⟨i, hi, hmiss i hi⟩
      have hdrop : U ⊓ A i < U := by
        refine lt_of_le_of_ne inf_le_left ?_
        intro heq
        have hmem := hin i hi
        have h' : w i ∈ U ⊓ A i := by rw [heq]; exact hmem
        exact hmiss i hi h'.2
      have acc := ih t hsmall (U ⊓ A i)
        (fun j hj => ⟨hin j (hsmall.1 hj), (Finset.mem_filter.mp hj).2⟩)
        (fun j hj => hmiss j (hsmall.1 hj))
        (fun j hj T hT => hstep j (hsmall.1 hj) T (hT.trans hsmall.1))
      have charge := hstep i hi (s \ t) Finset.sdiff_subset U (hin i hi) (by
        intro j hj
        obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hj
        exact ⟨hin j hs, fun hA => ht (Finset.mem_filter.mpr ⟨hs,hA⟩)⟩)
      have split := Finset.card_sdiff_add_card_eq_card hsmall.1
      have dim := Submodule.finrank_lt_finrank_of_lt hdrop
      have pay := Nat.mul_le_mul_left b dim
      rw [Nat.mul_succ] at pay
      rw [Nat.add_mul, one_mul] at acc ⊢
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
      exact Nat.zero_le _

/-- The exact integral quadratic bound after summing all charges. -/
lemma sharp_arithmetic (m a n : ℕ) (ha : a ≤ m)
    (h : n + 2*a ≤ 2*m + 2 + (m-a+1)*a) :
    n ≤ (m+3)^2/4 := by
  rw [Nat.le_div_iff_mul_le (by decide)]
  have h' := Int.ofNat_le.mpr h
  rw [← Int.ofNat_le]
  push_cast [Int.ofNat_sub ha] at h' ⊢
  nlinarith [sq_nonneg ((m : ℤ) - 1 - 2*a)]

/-- Include the distinguished index and the first layer. The first chosen
radical has dimension a. Its projection can only have smaller dimension. -/
theorem sharp (w : I → W) (A : I → Submodule F W)
    (m a : ℕ) (ha : a ≤ m) (s : Finset I) (i : I)
    (hA : finrank F (A i) ≤ a)
    (hmiss : ∀ j ∈ s, w j ∉ A j)
    (hfirst : ∀ T : Finset I, T ⊆ s → (∀ j ∈ T, w j ∉ A i) →
      T.card + 2*a ≤ 2*m + 1)
    (hstep : ∀ j ∈ s, ∀ T : Finset I, T ⊆ s → ∀ Y : Submodule F W,
      w j ∈ Y → (∀ k ∈ T, w k ∈ Y ∧ w k ∉ A j) →
      T.card + finrank F (Y ⊓ A j : Submodule F W) ≤ m-a + finrank F Y) :
    s.card + 1 ≤ (m+3)^2/4 := by
  classical
  let t := s.filter (fun j => w j ∈ A i)
  have hsub : t ⊆ s := Finset.filter_subset _ _
  have layer := hfirst (s \ t) Finset.sdiff_subset (by
    intro j hj h
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hj
    exact ht (Finset.mem_filter.mpr ⟨hs,h⟩))
  have rest := remaining w A (m-a) t (A i)
    (fun j hj => (Finset.mem_filter.mp hj).2)
    (fun j hj => hmiss j (hsub hj))
    (fun j hj T hT => hstep j (hsub hj) T (hT.trans hsub))
  have := Finset.card_sdiff_add_card_eq_card hsub
  have := Nat.mul_le_mul_left (m-a+1) hA
  apply sharp_arithmetic m a _ ha
  omega

end Summation
section Pairs

variable {I : Type*}

/-- A family with nonzero squares and diagonal Gram matrix is
independent even modulo a subspace orthogonal to every member. -/
lemma independent_pairs [Fintype I] (Q : LinearMap.BilinForm F W)
    (p : I → W) (R : Submodule F W)
    (ho : ∀ i j, i ≠ j → Q (p i) (p j) = 0)
    (hs : ∀ i, Q (p i) (p i) ≠ 0)
    (hr : ∀ r ∈ R, ∀ i, Q r (p i) = 0) :
    finrank F (Submodule.span F (Set.range p)) = Fintype.card I ∧
      Disjoint (Submodule.span F (Set.range p)) R := by
  classical
  constructor
  · exact finrank_span_eq_card
      (LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := Q) (v := p) ho hs)
  · apply Submodule.disjoint_def.mpr
    intro x hx hxR
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hx
    have hc (i : I) : c i = 0 := by
      have h := hr _ hxR i
      simp only [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left] at h
      rw [Finset.sum_eq_single i] at h
      · exact (mul_eq_zero.mp h).resolve_right (hs i)
      · intro j _ hn
        rw [ho j i hn, mul_zero]
      · simp
    simp [hc]

/-- All cardinal estimates obtained by comparing with a realization
that omits i. This predicate no longer mentions the comparison space. -/
def Charges (m : ℕ) (w : I → W) (i : I) (A : Submodule F W) : Prop :=
  w i ∉ A ∧ ∀ (T : Finset I) (U : Submodule F W),
    (∀ j ∈ T, w j ∈ U ∧ w j ∉ A) →
    T.card + 2*finrank F A ≤ 2*m+1 ∧
    (w i ∈ U → T.card + finrank F (U ⊓ A : Submodule F W) +
      finrank F A ≤ m + finrank F U)

/-- The old realization omits index 0 and has labels u. Its missing
pairings are c. The alternative realization omits i and has label v at
index 0. The last two hypotheses exclude restoration in either direction. -/
theorem compare_deletions (m : ℕ) (i : I) (u : I → V) (c : I → F) (z : I → Z)
    (hd : finrank F V ≤ m) (he : finrank F Z ≤ m)
    (hspan : ∀ x, (∀ j, B x (u j) = 0) → x = 0)
    (hC : ∀ y, (∀ z, C y z = 0) → y = 0)
    (hpair : ∀ j, j ≠ i → ∀ k, k ≠ i → j ≠ k → B (u j) (u k) = C (z j) (z k))
    (hv : ∀ j, j ≠ i → C v (z j) = c j)
    (h₀ : ∀ x, B x x = C v v → (∀ j, B x (u j) = c j) → False)
    (hi : ∀ y, C y y = B (u i) (u i) → C v y = c i →
      (∀ j, j ≠ i → C y (z j) = B (u i) (u j)) → False) :
    ∃ A : Submodule F (V × F), Charges m (fun j => (u j,c j)) i A := by
  classical
  let w (j : I) := (u j, c j)
  let p (j : I) := (u j, z j)
  let Q : LinearMap.BilinForm F (V × Z) :=
    B.comp (fst F V Z) (fst F V Z) - C.comp (snd F V Z) (snd F V Z)
  let Q' : LinearMap.BilinForm F (V × Z) := Q.flip
  let L := Submodule.span F (Set.range (fun j : {j // j ≠ i} => p j))
  let R := L ⊓ Q'.orthogonal L
  let A := R.map (label C v)
  have hp (j : I) (hj : j ≠ i) : p j ∈ L :=
    Submodule.subset_span ⟨⟨j,hj⟩,rfl⟩
  have orth : ∀ r ∈ R, ∀ t ∈ L, B r.1 t.1 = C r.2 t.2 := by
    intro r hr t ht
    exact sub_eq_zero.mp (hr.2 t ht)
  have lp (j : I) (hj : j ≠ i) : label C v (p j) = w j :=
    Prod.ext rfl (hv j hj)
  have nonzero (j : I) (hj : j ≠ i) (hout : w j ∉ A) : Q (p j) (p j) ≠ 0 := by
    intro hjj
    apply hout
    refine ⟨p j, ⟨hp j hj, ?_⟩, lp j hj⟩
    have hker : L ≤ ker (Q (p j)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨k,hk⟩,rfl⟩
      apply mem_ker.mpr
      change Q (p j) (p k) = 0
      by_cases heq : j = k
      · exact heq ▸ hjj
      exact sub_eq_zero.mpr (hpair j hj k hk heq)
    exact fun _ ht => mem_ker.mp (hker ht)
  have hB : ∀ x, (∀ y, B x y = 0) → x = 0 :=
    fun x hx => hspan x (fun j => hx (u j))
  have test : ∀ (r : R) (a : F), r.val.2 = a • v →
      B r.val.1 (u i) = a * c i → r = 0 ∧ a = 0 := by
    apply no_dependence B C v (fun j : {j // j ≠ i} => u j) (fun j => z j) R (w i)
    · exact fun r hr => orth _ hr r hr.1
    · exact fun r hr j => orth _ hr _ (hp _ j.property)
    · intro x hxi hx
      apply hspan
      intro j
      by_cases hji : j = i
      · exact hji.symm ▸ hxi
      exact hx ⟨j,hji⟩
    · intro x hs hxi hx
      apply h₀ x hs
      intro j
      by_cases hji : j = i
      · exact hji.symm ▸ hxi
      exact (hx ⟨j,hji⟩).trans (hv j hji)
  refine ⟨A, ?_, ?_⟩
  · rintro ⟨r,hr,hrw⟩
    have hx : r.1 = u i := congrArg Prod.fst hrw
    refine hi r.2 ?_ (congrArg Prod.snd hrw) ?_
    · rw [← hx]
      exact (orth _ hr r hr.1).symm
    · intro j hj
      rw [← hx]
      exact (orth _ hr _ (hp j hj)).symm
  intro T U hT
  let J := T.erase i
  let q : J → V × Z := fun j => p j
  let X := Submodule.span F (Set.range q)
  have hj (j : J) : j.val ≠ i ∧ j.val ∈ T := Finset.mem_erase.mp j.property
  obtain ⟨hsize,hdis⟩ := independent_pairs Q q R
    (fun j k h => sub_eq_zero.mpr
      (hpair _ (hj j).1 _ (hj k).1 (fun e => h (Subtype.ext e))))
    (fun j => nonzero _ (hj j).1 (hT _ (hj j).2).2)
    (fun r hr j => sub_eq_zero.mpr (orth _ hr _ (hp _ (hj j).1)))
  have hXL : X ⊔ R ≤ L := by
    apply sup_le _ inf_le_left
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact hp _ (hj j).1
  have hRU : X.map (label C v) ≤ U := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_comap.mpr ((lp _ (hj j).1).symm ▸ (hT _ (hj j).2).1)
  have hcost : T.card ≤ finrank F X + 1 := by
    unfold X
    rw [hsize, Fintype.card_coe]
    unfold J
    by_cases hit : i ∈ T
    · exact (Finset.card_erase_add_one hit).ge
    rw [Finset.erase_eq_of_notMem hit]
    omega
  have hA : finrank F A ≤ finrank F R := Submodule.finrank_map_le _ _
  constructor
  · have := first_coverage B C R X hB hC hdis (fun r hr t ht => orth r hr t (hXL ht))
    omega
  · intro hwi
    have bound := new_coverage B C v R X U (w i) hwi hC test hdis hRU
      (fun r hr t ht => orth r hr t (hXL ht))
    change T.card + finrank F (U ⊓ A : Submodule F (V × F)) +
      finrank F A ≤ m + finrank F U
    unfold A at *
    omega

/-- Bundle the projected radicals and choose the smallest one first. -/
lemma sum_charges [FiniteDimensional F W] [Fintype I] (m : ℕ) (w : I → W)
    (h : ∀ i, ∃ A : Submodule F W, Charges m w i A) :
    Fintype.card I + 1 ≤ (m+3)^2/4 := by
  classical
  choose A hA using h
  let s : Finset I := Finset.univ
  rw [← Finset.card_univ]
  by_cases hs : s.Nonempty
  · obtain ⟨i, _, hm⟩ := Finset.exists_min_image s (fun j => finrank F (A j)) hs
    have ha : finrank F (A i) ≤ m := by
      have := ((hA i).2 ∅ ⊤ (by simp)).1
      simp only [Finset.card_empty] at this
      omega
    apply sharp w A m _ ha s i le_rfl (fun j _ => (hA j).1)
    · intro T _ hT
      exact ((hA i).2 T ⊤ (fun j hj => ⟨Submodule.mem_top,hT j hj⟩)).1
    · intro j hj T _ U hu hT
      have := ((hA j).2 T U hT).2 hu
      have := hm j hj
      omega
  · have hx : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    change s.card + 1 ≤ _
    rw [hx, Finset.card_empty, Nat.le_div_iff_mul_le (by decide)]
    exact Nat.pow_le_pow_left (show 2 ≤ m+3 by omega) 2

end Pairs

/-- A normalized minimal failure. For each second deletion one may use
an entirely different target space and form. The two non-restoration
hypotheses express that no missing vector can be added, even with its
square copied from another deletion. -/
theorem upper_bound {I : Type*} [Fintype I]
    {Y : I → Type*} [∀ i, AddCommGroup (Y i)] [∀ i, Module F (Y i)]
    [∀ i, FiniteDimensional F (Y i)]
    (D : ∀ i, LinearMap.BilinForm F (Y i))
    (m : ℕ) (u : I → V) (c : I → F) (z : ∀ i, I → Y i) (y : ∀ i, Y i)
    (hd : finrank F V ≤ m) (he : ∀ i, finrank F (Y i) ≤ m)
    (hspan : ∀ x, (∀ j, B x (u j) = 0) → x = 0)
    (hD : ∀ i x, (∀ t, D i x t = 0) → x = 0)
    (hpair : ∀ i j, j ≠ i → ∀ k, k ≠ i → j ≠ k →
      B (u j) (u k) = D i (z i j) (z i k))
    (hv : ∀ i j, j ≠ i → D i (y i) (z i j) = c j)
    (h₀ : ∀ i x, B x x = D i (y i) (y i) → (∀ j, B x (u j) = c j) → False)
    (hi : ∀ i x, D i x x = B (u i) (u i) → D i (y i) x = c i →
      (∀ j, j ≠ i → D i x (z i j) = B (u i) (u j)) → False) :
    Fintype.card I + 1 ≤ (m+3)^2/4 := by
  apply sum_charges (F := F) m (fun i => (u i,c i))
  intro i
  exact compare_deletions B (D i) (y i) m i u c (z i) hd (he i) hspan
    (hD i) (hpair i) (hv i) (h₀ i) (hi i)

section Normalization

variable {F I V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Validity tests only pairs inside the selected finite set.
Every diagonal constraint is a separate, arbitrary set. -/
def Valid (B : LinearMap.BilinForm F V) (σ : I → I → F) (S : I → Set F)
    (s : Finset I) (u : I → V) : Prop :=
  (∀ i ∈ s, B (u i) (u i) ∈ S i) ∧
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B (u i) (u j) = σ i j

/-- Replace the span of the chosen vectors by a complement of its
radical. The new vectors still lie in the original model space. -/
theorem normalize (B : LinearMap.BilinForm F V) (hB : B.IsSymm)
    (σ : I → I → F) (S : I → Set F) (s : Finset I)
    (u : I → V) (h : Valid B σ S s u) :
    ∃ P : Submodule F V, ∃ y : I → P,
      Valid (B.restrict P) σ S s y ∧
      ∀ x : P, (∀ j ∈ s, B.restrict P x (y j) = 0) → x = 0 := by
  classical
  let L := Submodule.span F (u '' (s : Set I))
  let R := L ⊓ B.orthogonal L
  obtain ⟨P,hdis,hsup⟩ :=
    IsModularLattice.exists_disjoint_and_sup_eq (show R ≤ L from inf_le_left)
  have hPL : P ≤ L := hsup ▸ (show P ≤ R ⊔ P from le_sup_right)
  have hu (i : I) (hi : i ∈ s) : u i ∈ L := Submodule.subset_span ⟨i,hi,rfl⟩
  have exists_y (j : I) : ∃ y : P, j ∈ s → ∀ p ∈ L, B p y = B p (u j) := by
    by_cases hj : j ∈ s
    · have hsupj : u j ∈ R ⊔ P := by rw [hsup]; exact hu j hj
      obtain ⟨r,hr,x,hx,heq⟩ := Submodule.mem_sup.mp hsupj
      refine ⟨⟨x,hx⟩, ?_⟩
      intro _ p hp
      have hzero : B p r = 0 := hr.2 p hp
      rw [← heq, map_add, hzero, zero_add]
    · exact ⟨0, fun hs => (hj hs).elim⟩
  choose y hy using exists_y
  have Gram (i : I) (hi : i ∈ s) (j : I) (hj : j ∈ s) :
      B.restrict P (y i) (y j) = B (u i) (u j) := by
    change B (y i) (y j) = _
    rw [hy j hj _ (hPL (y i).property), hB.eq, hy i hi _ (hu j hj), hB.eq]
  refine ⟨P,y,⟨fun i hi => (Gram i hi i hi).symm ▸ h.1 i hi,
    fun i hi j hj hij => (Gram i hi j hj).trans (h.2 i hi j hj hij)⟩, ?_⟩
  intro x hx
  have hxL := hPL x.property
  have hker : L ≤ ker (B x) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    apply mem_ker.mpr
    rw [← hy j hj _ hxL]
    exact hx j hj
  have hxR : x.val ∈ R := by
    refine ⟨hxL, fun p hp => ?_⟩
    exact (hB.eq p _).trans (mem_ker.mp (hker hp))
  exact Subtype.ext (Submodule.disjoint_def.mp hdis _ hxR x.property)

/-- Adding a single correctly paired vector suffices for restoration. -/
lemma restore [DecidableEq I] (B : LinearMap.BilinForm F V) (hB : B.IsSymm)
    (σ : I → I → F) (hσ : ∀ i j, σ i j = σ j i) (S : I → Set F)
    (s : Finset I) (i : I) (u : I → V) (h : Valid B σ S (s.erase i) u)
    (x : V) (hx : B x x ∈ S i) (hpair : ∀ j ∈ s.erase i, B x (u j) = σ i j) :
    Valid B σ S s (Function.update u i x) := by
  constructor
  · intro j hj
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact hx
    rw [Function.update_of_ne hji]
    exact h.1 j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  intro j hj k hk hjk
  by_cases hji : j = i
  · subst j
    rw [Function.update_self, Function.update_of_ne (Ne.symm hjk)]
    exact hpair k (Finset.mem_erase.mpr ⟨Ne.symm hjk,hk⟩)
  rw [Function.update_of_ne hji]
  by_cases hki : k = i
  · subst k
    rw [Function.update_self, hB.eq, hσ]
    exact hpair j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  rw [Function.update_of_ne hki]
  exact h.2 j (Finset.mem_erase.mpr ⟨hji,hj⟩) k (Finset.mem_erase.mpr ⟨hki,hk⟩) hjk

end Normalization

section Family

variable {F I K : Type*} [Field F]
    {Y : K → Type*} [∀ k, AddCommGroup (Y k)] [∀ k, Module F (Y k)]
    (D : ∀ k, LinearMap.BilinForm F (Y k))
    (σ : I → I → F) (S : I → Set F)

/-- A whole realization must use one member of the prescribed family.
Different restrictions may use different members. -/
def Realizable (s : Finset I) : Prop :=
  ∃ k, ∃ u : I → Y k, Valid (D k) σ S s u

/-- A normalized representation in an actual subspace of an allowed
space, so a successful extension remains in the family. -/
structure Reduced (s : Finset I) where
  k : K
  P : Submodule F (Y k)
  u : I → P
  valid : Valid ((D k).restrict P) σ S s u
  detects : ∀ x : P, (∀ j ∈ s, (D k).restrict P x (u j) = 0) → x = 0

variable (hD : ∀ k, (D k).IsSymm) (hσ : ∀ i j, σ i j = σ j i)

include hD in
lemma reduce_valid (s : Finset I) (h : Realizable D σ S s) :
    Nonempty (Reduced D σ S s) := by
  obtain ⟨k,u,hu⟩ := h
  obtain ⟨P,y,hy,hd⟩ := normalize (D k) (hD k) σ S s u hu
  exact ⟨⟨k,P,y,hy,hd⟩⟩

include hD hσ in
lemma cannot_restore [DecidableEq I] (s : Finset I) (i : I)
    (r : Reduced D σ S (s.erase i)) (hn : ¬Realizable D σ S s)
    (x : r.P) (hx : (D r.k).restrict r.P x x ∈ S i)
    (hp : ∀ j ∈ s.erase i, (D r.k).restrict r.P x (r.u j) = σ i j) : False := by
  apply hn
  exact ⟨r.k, _, restore (D r.k) (hD r.k) σ hσ S s i
    (fun j => (r.u j).val) r.valid x.val hx hp⟩

variable [∀ k, FiniteDimensional F (Y k)]
    (m : ℕ) (hd : ∀ k, finrank F (Y k) ≤ m)

include hD hσ hd in
theorem minimal_failure [DecidableEq I] (s : Finset I)
    (hn : ¬Realizable D σ S s)
    (hdel : ∀ i ∈ s, Realizable D σ S (s.erase i)) :
    s.card ≤ (m+3)^2/4 := by
  classical
  by_cases h : s.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]
    exact Nat.zero_le _
  obtain ⟨o,ho⟩ := h
  let J := ↥(s.erase o)
  have index (i : J) : i.val ≠ o ∧ i.val ∈ s := Finset.mem_erase.mp i.property
  let a := Classical.choice (reduce_valid D σ S hD _ (hdel o ho))
  let b (i : J) := Classical.choice (reduce_valid D σ S hD _ (hdel i.val (index i).2))
  let B := (D a.k).restrict a.P
  let C (i : J) := (D (b i).k).restrict (b i).P
  let u (j : J) := a.u j.val
  let z (i j : J) := (b i).u j.val
  let y (i : J) := (b i).u o
  let c (j : J) := σ o j.val
  have old (j : J) : j.val ∈ s.erase o := j.property
  have keep (i j : J) (hji : j ≠ i) : j.val ∈ s.erase i.val :=
    Finset.mem_erase.mpr ⟨fun he => hji (Subtype.ext he), (index j).2⟩
  have new (i : J) : o ∈ s.erase i.val :=
    Finset.mem_erase.mpr ⟨(index i).1.symm,ho⟩
  rw [← Finset.card_erase_add_one ho, ← Fintype.card_coe]
  refine upper_bound B (Y := fun i : J => ↥(b i).P) C m u c z y
    (a.P.finrank_le.trans (hd _)) (fun i => (b i).P.finrank_le.trans (hd _))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact a.detects x (fun j hj => hx ⟨j,hj⟩)
  · intro i x hx
    exact (b i).detects x (fun j _ => hx ((b i).u j))
  · intro i j hji k hki hjk
    have hne : j.val ≠ k.val := fun he => hjk (Subtype.ext he)
    exact (a.valid.2 _ (old j) _ (old k) hne).trans
      ((b i).valid.2 _ (keep i j hji) _ (keep i k hki) hne).symm
  · intro i j hji
    exact (b i).valid.2 _ (new i) _ (keep i j hji) (index j).1.symm
  · intro i x hx hp
    apply cannot_restore D σ S hD hσ s o a hn x
    · rw [hx]
      exact (b i).valid.1 _ (new i)
    · exact fun j hj => hp ⟨j,hj⟩
  · intro i x hx ho' hp
    apply cannot_restore D σ S hD hσ s i.val (b i) hn x
    · rw [hx]
      exact a.valid.1 _ (old i)
    · intro j hj
      by_cases hjo : j = o
      · subst j
        exact ((hD (b i).k).eq x.val ((b i).u o).val).trans (ho'.trans (hσ _ _))
      obtain ⟨hji,hjs⟩ := Finset.mem_erase.mp hj
      let j' : J := ⟨j,Finset.mem_erase.mpr ⟨hjo,hjs⟩⟩
      have hne : j' ≠ i := fun he => hji (congrArg Subtype.val he)
      exact (hp j' hne).trans (a.valid.2 _ (old i) _ (old j') hji.symm)

include hD hσ hd in
/-- The free-diagonal upper bound for arbitrary symmetric bilinear
forms in the prescribed family. No normalization is assumed. -/
theorem small_failure (s : Finset I) (hn : ¬Realizable D σ S s) :
    ∃ t ⊆ s, t.card ≤ (m+3)^2/4 ∧ ¬Realizable D σ S t := by
  classical
  let bad := s.powerset.filter (fun t => ¬Realizable D σ S t)
  have hs : s ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hx => hx), hn⟩
  obtain ⟨t,ht,hmin⟩ := Finset.exists_min_image bad Finset.card ⟨s,hs⟩
  obtain ⟨hts,htn⟩ := Finset.mem_filter.mp ht
  have hsub := Finset.mem_powerset.mp hts
  refine ⟨t,hsub,?_,htn⟩
  apply minimal_failure D σ S hD hσ m hd t htn
  intro i hi
  by_contra hfail
  have hin : t.erase i ∈ bad := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hsub), hfail⟩
  exact (Finset.card_lt_card (Finset.erase_ssubset hi)).not_ge (hmin _ hin)

end Family
end Factor16
