import Arithmetic.Rank.Profiles.HoleError

/-!
Independent entries for a rectangular affine pencil. Product coordinates
encode the pivot, private rows and common rows. A blank is a completely
free endomorphism at its own scalar matrix position. The same scalar
coefficients work at every size. No optimization over a field extension
or assumption on its cardinality is used.
-/
noncomputable section
namespace IndependentHoles
open Module LinearMap RankGap.Transfer

variable {K R C G E I : Type} [Field K] [AddCommGroup E] [Module K E]
  [Fintype I] [Fintype R] [Fintype C] [Fintype G] [DecidableEq C]

def copies (R C : Type) [Fintype R] [Fintype C] :=
  3 * Fintype.card R * Fintype.card C + 1

def width (R C G : Type) [Fintype R] [Fintype C] [Fintype G] :=
  1 + Fintype.card R + Fintype.card R * Fintype.card C + Fintype.card G

/-- The full partial matrix evaluated on the independent slots q. -/
def completion (L : Pencil K R C G) (q : I → Blanks K R C G E) :=
  pivot (diagonal (fun t => B (q t)))
    (strip (fun _ => common) (fun t => A L (q t)))
    (strip (fun _ => 0) (fun t => D L (q t)))

omit [Fintype R] in
theorem complement (L : Pencil K R C G) (q : I → Blanks K R C G E) :
    strip (fun _ => (0 : Columns C E →ₗ[K] (R → E))) (fun t => D L (q t)) -
      (strip (fun _ => common) (fun t => A L (q t))).comp (diagonal (fun t => B (q t))) =
    strip (fun t => Z (q t)) (fun t => S L (q t)) := by
  apply LinearMap.ext
  intro x
  rw [sub_apply,comp_apply,strip_apply,strip_apply,strip_apply]
  apply Prod.ext
  · change (∑ _ : I, (0 : R → E)) - (∑ t, common (K:=K) (B (q t) (x t))) =
      ∑ t, Z (q t) (x t)
    have hn (t : I) : common (K:=K) (B (q t) (x t)) = -Z (q t) (x t) := rfl
    rw [Finset.sum_const_zero]
    simp only [hn,Finset.sum_neg_distrib,zero_sub,neg_neg]
  · rfl

variable [FiniteDimensional K E]

theorem completed_rank (L : Pencil K R C G) (q : I → Blanks K R C G E) :
    rk (completion L q) = Fintype.card I * width R C G * finrank K E +
      rk (strip (fun t => Z (q t)) (fun t => S L (q t))) := by
  rw [completion,pivot_rank,complement]
  congr 1
  simp only [Pivots,finrank_pi_fintype,finrank_prod,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,width]
  ring

omit [Fintype R] [DecidableEq C] [FiniteDimensional K E] in
def affineRanks (L : Pencil K R C G) (E : Type) [AddCommGroup E] [Module K E] :=
  Set.range (fun x : G → End K E => rk (now L x))

def completedRanks (L : Pencil K R C G) (E : Type) [AddCommGroup E] [Module K E] :=
  Set.range (fun q : Fin (copies R C) → Blanks K R C G E => rk (completion L q))

theorem lower (L : Pencil K R C G) (q : Fin (copies R C) → Blanks K R C G E) :
    copies R C * width R C G * finrank K E + sInf (affineRanks L E) ≤
      rk (completion L q) := by
  rw [completed_rank,Fintype.card_fin]
  apply Nat.add_le_add_left
  apply paid _ _ (3 * Fintype.card R * Fintype.card C) _ (Fintype.card_fin _)
  intro t
  exact (Nat.sInf_le (show rk (now L (q t).x) ∈ affineRanks L E from
    ⟨_,rfl⟩)).trans (copy_bound L (q t))

theorem upper (L : Pencil K R C G) (x : G → End K E) :
    rk (completion L (fun _ : Fin (copies R C) => fill L x)) ≤
      copies R C * width R C G * finrank K E + rk (now L x) := by
  rw [completed_rank,Fintype.card_fin]
  apply Nat.add_le_add_left
  have h := strip_equal (Z (fill L x)) (fun _ : Fin (copies R C) => S L (fill L x))
    (fun _ => fill_zero L x)
  rw [Z_rank] at h
  exact h

/-- The affine rank minimum is attained over the ground field. Its repeated
optimizer fills all private rows with zero after the Schur complement. -/
theorem attained (L : Pencil K R C G) (E : Type) [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] :
    IsLeast (completedRanks L E)
      (copies R C * width R C G * finrank K E + sInf (affineRanks L E)) := by
  have hn : (affineRanks L E).Nonempty := ⟨_,0,rfl⟩
  obtain ⟨x,hx⟩ := Nat.sInf_mem hn
  change rk (now L x) = sInf (affineRanks L E) at hx
  constructor
  · let q : Fin (copies R C) → Blanks K R C G E := fun _ => fill L x
    have hh := upper L x
    rw [hx] at hh
    exact ⟨q,le_antisymm hh (lower L q)⟩
  · rintro _ ⟨q,rfl⟩
    exact lower L q

/-- The exact rank profile, with each block acting on N coordinates. -/
theorem independent_entries (L : Pencil K R C G) (N : ℕ) :
    sInf (completedRanks L (Fin N → K)) =
      copies R C * width R C G * N + sInf (affineRanks L (Fin N → K)) := by
  simpa only [finrank_pi,Fintype.card_fin] using (attained L (Fin N → K)).csInf_eq

end IndependentHoles
