import Arithmetic.Arrangements.Triples.TripleBlocks

/-!
The interval formula for vector spaces, in dimensions. A cut incurs
column losses and row losses. Subtract the rank of summation in the
quotient and the rank of simultaneous reduction on the cut space.
The residual is the sum of the kernel and cokernel dimensions.
-/
noncomputable section
namespace TripleDefect
open Module Submodule
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def residual (L U : Triple K V) (W : Submodule K V) :=
  cut L U W - loss (total L) W - loss W (core U)

def residuals (L U : Triple K V) := Set.range (residual L U)

variable [FiniteDimensional K V] {L U Y : Triple K V}

theorem sup_growth {A B X Z : Submodule K V} (ha : A ≤ X) (hb : B ≤ Z) :
    dim (X ⊔ Z) + dim A + dim B ≤ dim (A ⊔ B) + dim X + dim Z := by
  have g := finrank_mono (inf_le_inf ha hb)
  have e := finrank_sup_add_finrank_inf_eq A B
  have f := finrank_sup_add_finrank_inf_eq X Z
  unfold dim
  omega

theorem inf_growth {A B X Z : Submodule K V} (ha : A ≤ X) (hb : B ≤ Z) :
    dim (X ⊓ Z) + dim A + dim B ≤ dim (A ⊓ B) + dim X + dim Z := by
  have g := finrank_mono (sup_le_sup ha hb)
  have e := finrank_sup_add_finrank_inf_eq A B
  have f := finrank_sup_add_finrank_inf_eq X Z
  unfold dim
  omega

theorem quotient_loss (A W : Submodule K V) : loss A W + dim W = dim (A ⊔ W) := by
  have l := loss_balance A W
  have e := finrank_sup_add_finrank_inf_eq A W
  unfold dim at *
  omega

theorem col_growth (h : Below L Y) (W : Submodule K V) :
    loss L.A W + loss L.B W + loss L.C W + loss (total Y) W ≤
    loss Y.A W + loss Y.B W + loss Y.C W + loss (total L) W := by
  have a := sup_growth (show L.B ⊔ W ≤ Y.B ⊔ W from sup_le_sup h.b le_rfl)
    (show L.C ⊔ W ≤ Y.C ⊔ W from sup_le_sup h.c le_rfl)
  have b := sup_growth (show L.A ⊔ W ≤ Y.A ⊔ W from sup_le_sup h.a le_rfl)
    (show (L.B ⊔ W) ⊔ (L.C ⊔ W) ≤ (Y.B ⊔ W) ⊔ (Y.C ⊔ W) by
      exact sup_le_sup (sup_le_sup h.b le_rfl) (sup_le_sup h.c le_rfl))
  have e (Z : Triple K V) : (Z.A ⊔ W) ⊔ ((Z.B ⊔ W) ⊔ (Z.C ⊔ W)) = total Z ⊔ W :=
    by unfold total; order
  rw [e,e] at b
  have d1 := quotient_loss L.A W
  have d2 := quotient_loss L.B W
  have d3 := quotient_loss L.C W
  have d4 := quotient_loss Y.A W
  have d5 := quotient_loss Y.B W
  have d6 := quotient_loss Y.C W
  have d7 := quotient_loss (total L) W
  have d8 := quotient_loss (total Y) W
  omega

theorem row_growth (h : Below Y U) (W : Submodule K V) :
    loss W U.A + loss W U.B + loss W U.C + loss W (core Y) ≤
    loss W Y.A + loss W Y.B + loss W Y.C + loss W (core U) := by
  have a := inf_growth (show W ⊓ Y.A ≤ W ⊓ U.A from inf_le_inf le_rfl h.a)
    (show W ⊓ Y.B ≤ W ⊓ U.B from inf_le_inf le_rfl h.b)
  have b := inf_growth
    (show W ⊓ Y.A ⊓ (W ⊓ Y.B) ≤ W ⊓ U.A ⊓ (W ⊓ U.B) by
      exact inf_le_inf (inf_le_inf le_rfl h.a) (inf_le_inf le_rfl h.b))
    (show W ⊓ Y.C ≤ W ⊓ U.C from inf_le_inf le_rfl h.c)
  have e (Z : Triple K V) : W ⊓ Z.A ⊓ (W ⊓ Z.B) ⊓ (W ⊓ Z.C) = W ⊓ core Z :=
    by unfold core; order
  rw [e,e] at b
  have d1 := loss_balance W Y.A
  have d2 := loss_balance W Y.B
  have d3 := loss_balance W Y.C
  have d4 := loss_balance W U.A
  have d5 := loss_balance W U.B
  have d6 := loss_balance W U.C
  have d7 := loss_balance W (core Y)
  have d8 := loss_balance W (core U)
  omega

theorem residual_le_defect (h : Between L U Y) : residual L U (pairs Y) ≤ defect Y := by
  let W := pairs Y
  have a := col_growth h.lo W
  have b := row_growth h.hi W
  have c := cut_le_price (show Between Y Y Y from
    ⟨⟨le_rfl,le_rfl,le_rfl⟩,⟨le_rfl,le_rfl,le_rfl⟩⟩)
  have s : W ≤ total Y := by unfold W pairs total; order
  have t : core Y ≤ W := by unfold W pairs core; order
  have d := loss_balance (total Y) W
  have e := loss_balance W (core Y)
  rw [inf_eq_right.mpr s] at d
  rw [inf_eq_right.mpr t] at e
  change cut Y Y W ≤ price Y at c
  change residual L U W ≤ _
  unfold residual cut
  unfold cut price at c
  omega

theorem inside_bound (Y : Triple K V) :
    size Y + defect Y ≤ 2 * dim (total Y) + dim (core Y) := by
  have a := finrank_mono (show Y.A ⊔ Y.B ≤ total Y by unfold total; order)
  have b := finrank_mono (show Y.A ⊔ Y.C ≤ total Y by unfold total; order)
  have c := finrank_mono (show Y.B ⊔ Y.C ≤ total Y by unfold total; order)
  have d := finrank_sup_add_finrank_inf_eq Y.A Y.B
  have e := finrank_sup_add_finrank_inf_eq Y.A Y.C
  have f := finrank_sup_add_finrank_inf_eq Y.B Y.C
  have p := price_balance Y
  unfold price size dim at *
  omega

theorem inc_defect (Y : Triple K V) :
    dim (total Y) + defect Y + dim (Y.A ⊓ Y.B) + dim (Y.A ⊓ Y.C) + dim (Y.B ⊓ Y.C) =
      size Y + dim (core Y) := by
  have p := price_balance Y
  have h := finrank_mono (show core Y ≤ total Y by unfold core total; order)
  unfold price dim at *
  omega

theorem pair_growth (Y : Triple K V) (W : Submodule K V) :
    let A := restrictTo Y W
    dim (core Y) + dim (A.A ⊓ A.B) ≤ dim (core A) + dim (Y.A ⊓ Y.B) := by
  intro A
  have h := inf_growth (show core Y ≤ Y.A ⊓ Y.B from inf_le_left)
    (show W ≤ W from le_rfl)
  rw [show Y.A ⊓ Y.B ⊓ W = A.A ⊓ A.B by unfold A restrictTo; dsimp; order,
      show core Y ⊓ W = core A by unfold core A restrictTo; dsimp; order] at h
  omega

omit [FiniteDimensional K V] in
theorem restrict_balance (h : Below L U) (W : Submodule K V) :
    restrictTo (intermediate L U W) W = restrictTo U W := by
  have e (X Z : Submodule K V) (hz : X ≤ Z) : (X ⊔ W ⊓ Z) ⊓ W = Z ⊓ W := by
    exact le_antisymm (inf_le_inf (sup_le hz inf_le_right) le_rfl)
      (le_inf ((inf_comm Z W).le.trans le_sup_right) inf_le_right)
  simp only [restrictTo,intermediate,e _ _ h.a,e _ _ h.b,e _ _ h.c]

theorem outside_bound (h : Below L U) (W : Submodule K V) :
    defect (intermediate L U W) + loss (total L) W ≤
    defect (restrictTo U W) + loss L.A W + loss L.B W + loss L.C W := by
  let Y := intermediate L U W
  let A := restrictTo U W
  have g : Below A Y := by
    have h' : Below (restrictTo Y W) Y := ⟨inf_le_left,inf_le_left,inf_le_left⟩
    rw [show restrictTo Y W = A from restrict_balance h W] at h'
    exact h'
  have b := finrank_mono (inf_le_inf g.a g.c)
  have c := finrank_mono (inf_le_inf g.b g.c)
  have p := pair_growth Y W
  dsimp only at p
  rw [show restrictTo Y W = A from restrict_balance h W] at p
  have d := inc_defect Y
  have e := inc_defect A
  have q : total Y = total L ⊔ total A := by
    unfold total Y A intermediate restrictTo
    dsimp
    order
  have w : total A ≤ W := restrict_le U W
  have j := finrank_sup_add_finrank_inf_eq (total L) (total A)
  rw [←q] at j
  have k := finrank_mono (show total L ⊓ total A ≤ total L ⊓ W from inf_le_inf le_rfl w)
  have l := loss_balance (total L) W
  have x : dim Y.A = loss L.A W + dim A.A := by
    simpa only [Y,A,intermediate,restrictTo,inf_comm W U.A] using layer_balance _ _ W h.a
  have y : dim Y.B = loss L.B W + dim A.B := by
    simpa only [Y,A,intermediate,restrictTo,inf_comm W U.B] using layer_balance _ _ W h.b
  have z : dim Y.C = loss L.C W + dim A.C := by
    simpa only [Y,A,intermediate,restrictTo,inf_comm W U.C] using layer_balance _ _ W h.c
  change defect Y + loss (total L) W ≤ defect A + loss L.A W +
      loss L.B W + loss L.C W
  unfold size dim at *
  omega

theorem defect_le_residual (h : Below L U) (W : Submodule K V) :
    defect (intermediate L U W) ≤ residual L U W := by
  let A := restrictTo U W
  have a : loss W U.A + dim A.A = dim W := by
    rw [show A.A = W ⊓ U.A from inf_comm _ _]
    exact loss_balance _ _
  have b : loss W U.B + dim A.B = dim W := by
    rw [show A.B = W ⊓ U.B from inf_comm _ _]
    exact loss_balance _ _
  have c : loss W U.C + dim A.C = dim W := by
    rw [show A.C = W ⊓ U.C from inf_comm _ _]
    exact loss_balance _ _
  have d := loss_balance W (core U)
  rw [show W ⊓ core U = core A by unfold core A restrictTo; dsimp; order] at d
  have e := inside_bound A
  have f : defect (intermediate L U W) + loss (total L) W ≤
      defect A + loss L.A W + loss L.B W + loss L.C W := outside_bound h W
  have g : dim (total A) ≤ dim W := finrank_mono (restrict_le _ _)
  unfold residual cut
  unfold size dim at *
  omega

/-- The interval formula over any field, expressed in dimensions. -/
theorem interval_identity (h : Below L U) :
    sInf (defects L U) = sInf (residuals L U) := by
  have e : (residuals L U).Nonempty := ⟨_,⊥,rfl⟩
  obtain ⟨W,hw⟩ := Nat.sInf_mem e
  have b (Y : Triple K V) (hy : Between L U Y) : sInf (residuals L U) ≤ defect Y :=
    (Nat.sInf_le (show residual L U (pairs Y) ∈ residuals L U from
      ⟨_,rfl⟩)).trans (residual_le_defect hy)
  have hi := intermediate_between h W
  have least : IsLeast (defects L U) (sInf (residuals L U)) :=
    ⟨⟨_,hi,le_antisymm ((defect_le_residual h W).trans hw.le) (b _ hi)⟩,
      by rintro _ ⟨Y,hy,rfl⟩; exact b Y hy⟩
  exact least.csInf_eq

end TripleDefect
