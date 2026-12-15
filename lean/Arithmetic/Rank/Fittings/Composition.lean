import Arithmetic.Rank.Fittings.Frame
import Arithmetic.Rank.Fittings.Obstruction
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
Additional exact lower-bound lemmas for the all-fields construction.
The code treats a fitting by its linear maps at the vertices. The final
contradiction starts after restricting each frame to its three axes,
expressing its two-coordinate kernel as a relation, and parametrizing
the injective test images. Identification of those hypotheses with
the finite graph and the explicit upper witnesses are not formalized.
-/

namespace RankGap

open Module

section Orthogonal

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Fintype I]

/-- The columns of pairwise forbidden vertices together inject. -/
theorem pack_injective (Q : I → V →ₗ[K] W) (L : I → W →ₗ[K] V)
    (diag : ∀ i x, L i (Q i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, L i (Q j x) = 0) :
    Function.Injective (fun x : I → V => ∑ i, Q i (x i)) := by
  have recover (x : I → V) (i : I) : L i (∑ j, Q j (x j)) = x i := by
    rw [map_sum, Fintype.sum_eq_single i]
    · exact diag i _
    · intro j ji
      exact off i j (Ne.symm ji) _
  intro x y eq
  funext i
  exact (recover x i).symm.trans ((congrArg (L i) eq).trans (recover y i))

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- Dimension bound from an independent set of anchors. -/
theorem anchor_bound (Q : I → V →ₗ[K] W) (L : I → W →ₗ[K] V)
    (diag : ∀ i x, L i (Q i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, L i (Q j x) = 0) :
    Fintype.card I * finrank K V ≤ finrank K W := by
  let f : (I → V) →ₗ[K] W := ∑ i, Q i ∘ₗ LinearMap.proj i
  have inj : Function.Injective f := by
    intro x y h
    apply pack_injective Q L diag off
    simpa only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply] using h
  simpa [finrank_pi_fintype] using LinearMap.finrank_le_finrank_of_injective inj

/-- Equality forces the sum of the context idempotents to be the identity. -/
theorem context_sum (Q : I → V →ₗ[K] W) (L : I → W →ₗ[K] V)
    (diag : ∀ i x, L i (Q i x) = x)
    (off : ∀ i j, i ≠ j → ∀ x, L i (Q j x) = 0)
    (dim : Fintype.card I * finrank K V = finrank K W) :
    (∑ i, (Q i ∘ₗ L i : End K W)) = 1 := by
  let f : (I → V) →ₗ[K] W := ∑ i, Q i ∘ₗ LinearMap.proj i
  have fx (x : I → V) : f x = ∑ i, Q i (x i) := by
    simp only [f, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have inj : Function.Injective f := by
    intro x y h
    apply pack_injective Q L diag off
    rw [fx, fx] at h
    exact h
  have eq : finrank K (I → V) = finrank K W := by simpa [finrank_pi_fintype] using dim
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp inj
  apply LinearMap.ext
  intro w
  obtain ⟨x, rfl⟩ := onto w
  rw [End.one_apply, fx, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.comp_apply, map_sum, Fintype.sum_eq_single i]
  · rw [diag]
  · intro j ji
    exact off i j (Ne.symm ji) _

end Orthogonal

section Wires

variable (K : Type*) [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- A relation is the graph of an invertible linear map. -/
def HasGraph (r : V → V → Prop) : Prop :=
  ∃ a : (End K V)ˣ, ∀ x y, r x y ↔ y = (a : End K V) x

variable [FiniteDimensional K V]

/-- A diagonal compression of U equal to plus or minus the coordinate
projection makes the corresponding row component an isomorphism. -/
theorem row_component (P U : End K W) (L : W →ₗ[K] V) (Q : V →ₗ[K] W)
    (J : V →ₗ[K] W) (inj : Function.Injective J) (axis : ∀ x, P (J x) = J x)
    (factor : U = Q ∘ₗ L) (block : P * U * P = P ∨ P * U * P = - P) :
    IsUnit (L ∘ₗ J : End K V) := by
  have h : Function.Injective (L ∘ₗ J : End K V) := by
    intro x y eq
    have same : (P * U * P) (J x) = (P * U * P) (J y) := by
      change L (J x) = L (J y) at eq
      simp only [End.mul_apply, axis, factor, LinearMap.comp_apply, eq]
    apply inj
    rcases block with b | b
    · simpa only [b, axis] using same
    · simpa only [b, LinearMap.neg_apply, axis, neg_inj] using same
  exact (End.isUnit_iff _).mpr ⟨h, LinearMap.surjective_of_injective h⟩

/-- Both possible signs occur in the exact frame theorem. -/
theorem frame_block (F : Frame (End K W)) (i : Axis) :
    F.p i * F.u * F.p i = F.p i ∨ F.p i * F.u * F.p i = - F.p i := by
  have all : i = 0 ∨ i = 1 ∨ i = 2 := by
    exact (by decide : ∀ j : Axis, j = 0 ∨ j = 1 ∨ j = 2) i
  rcases all with rfl | rfl | rfl
  · exact Or.inl F.selector.1
  · exact Or.inl F.selector.2.1
  · exact Or.inr F.selector.2.2

/-- Kernel of a selector restricted to two coordinate axes. -/
theorem frame_kernel (F : Frame (End K W)) (i j : Axis)
    (L : W →ₗ[K] V) (Q : V →ₗ[K] W) (factor : F.u = Q ∘ₗ L)
    (Ji Jj : V →ₗ[K] W) (inj_i : Function.Injective Ji) (inj_j : Function.Injective Jj)
    (axis_i : ∀ x, F.p i (Ji x) = Ji x) (axis_j : ∀ x, F.p j (Jj x) = Jj x) :
    HasGraph K (fun x y => L (Ji x + Jj y) = 0) := by
  have a := row_component K _ _ L Q Ji inj_i axis_i factor (frame_block K F i)
  have b := row_component K _ _ L Q Jj inj_j axis_j factor (frame_block K F j)
  refine ⟨-(b.unit⁻¹ * a.unit), ?_⟩
  intro x y
  have reverse : (↑(b.unit⁻¹) : End K V) (L (Jj y)) = y := by
    exact DFunLike.congr_fun (Units.inv_mul b.unit) y
  have cancel : L (Jj ((↑(b.unit⁻¹) : End K V) (L (Ji x)))) = L (Ji x) := by
    exact DFunLike.congr_fun (Units.mul_inv b.unit) (L (Ji x))
  dsimp only
  rw [map_add, Units.val_neg, Units.val_mul, LinearMap.neg_apply, End.mul_apply]
  change L (Ji x) + L (Jj y) = 0 ↔ y = - (↑(b.unit⁻¹) : End K V) (L (Ji x))
  constructor
  · intro h
    have h' := congrArg (↑(b.unit⁻¹) : End K V) (neg_eq_iff_add_eq_zero.mpr h)
    rw [map_neg, reverse] at h'
    exact h'.symm
  · intro h
    rw [h, map_neg, map_neg, cancel, add_neg_cancel]

/-- Matching the two halves in order. -/
def aligned {X : Type*} (r s : X → X → Prop) (x y : X × X) : Prop :=
  r x.1 y.1 ∧ s x.2 y.2

/-- Matching the two halves in swapped order. -/
def crossed {X : Type*} (r s : X → X → Prop) (x y : X × X) : Prop :=
  r x.1 y.2 ∧ s x.2 y.1

theorem aligned_graph (r s : V → V → Prop) (hr : HasGraph K r) (hs : HasGraph K s) :
    HasGraph K (aligned r s) := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  let f := (a : End K V).prodMap (b : End K V)
  have h : Function.Injective f :=
    ((End.isUnit_iff _).mp a.isUnit).1.prodMap ((End.isUnit_iff _).mp b.isUnit).1
  have u := (End.isUnit_iff f).mpr ⟨h, LinearMap.surjective_of_injective h⟩
  refine ⟨u.unit, ?_⟩
  intro x y
  rw [u.unit_spec]
  simp only [aligned, ha, hb, f, LinearMap.prodMap_apply, Prod.ext_iff]

theorem crossed_graph (r s : V → V → Prop) (hr : HasGraph K r) (hs : HasGraph K s) :
    HasGraph K (crossed r s) := by
  obtain ⟨a, ha⟩ := aligned_graph K r s hr hs
  let swap := LinearEquiv.prodComm K V V
  let f := swap.toLinearMap ∘ₗ (a : End K (V × V))
  have h : Function.Injective f :=
    swap.injective.comp ((End.isUnit_iff _).mp a.isUnit).1
  have u := (End.isUnit_iff f).mpr ⟨h, LinearMap.surjective_of_injective h⟩
  refine ⟨u.unit, ?_⟩
  intro x y
  rw [u.unit_spec]
  change aligned r s x y.swap ↔ y = ((a : End K (V × V)) x).swap
  rw [ha]
  exact Prod.swap_eq_iff_eq_swap

omit [FiniteDimensional K V] in
theorem aligned_ne_crossed [Nontrivial V] (r s t w : V → V → Prop)
    (hr : HasGraph K r) (hs : HasGraph K s) (hw : HasGraph K w) :
    aligned r s ≠ crossed t w := by
  obtain ⟨a, ha⟩ := hr
  obtain ⟨b, hb⟩ := hs
  obtain ⟨c, hc⟩ := hw
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have test : aligned r s (v, 0) ((a : End K V) v, 0) :=
    ⟨(ha _ _).mpr rfl, (hb _ _).mpr (map_zero _).symm⟩
  intro eq
  rw [eq] at test
  have bad : (a : End K V) v = (c : End K V) 0 := (hc _ _).mp test.2
  rw [map_zero, ← map_zero (a : End K V)] at bad
  exact hv (((End.isUnit_iff _).mp a.isUnit).1 bad)

/-- The two test vertices supply an injective joint column map. -/
def FullTest (r s t : V → V → Prop) : Prop :=
  ∃ X Y Z : End K V,
    (∀ v, X v = 0 → Y v = 0 → Z v = 0 → v = 0) ∧
    (∀ v, r (X v) (Y v)) ∧ (∀ v, s (Y v) (Z v)) ∧ (∀ v, t (X v) (Z v))

theorem test_composition (r s t : V → V → Prop)
    (a b c : (End K V)ˣ)
    (ha : ∀ x y, r x y ↔ y = (a : End K V) x)
    (hb : ∀ x y, s x y ↔ y = (b : End K V) x)
    (hc : ∀ x y, t x y ↔ y = (c : End K V) x)
    (passing : FullTest K r s t) : c = b * a := by
  obtain ⟨X, Y, Z, inj, p, q, u⟩ := passing
  have y (v) := (ha _ _).mp (p v)
  have z (v) := (hc _ _).mp (u v)
  have hX : Function.Injective X := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v h
    exact inj v h (by rw [y, h, map_zero]) (by rw [z, h, map_zero])
  apply Units.ext
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := LinearMap.surjective_of_injective hX x
  rw [Units.val_mul, End.mul_apply, ← y, ← z]
  exact (hb _ _).mp (q v)

end Wires

section Algebra

/-- The all-characteristics finite-dimensional obstruction. -/
theorem force_reference (K : Type*) [Field K] {R : Type*} [Ring R]
    [Algebra K R] [FiniteDimensional K R] (a c t r : Rˣ)
    (ht : t * a = a * a * t)
    (hd : c * (a * a) = a * a * c)
    (hr : c * a = r * (a * c)) : r = 1 := by
  have comm : c * a = a * c := by
    apply Units.ext
    exact commutes_of_commutes_square (R := R) K a c t (↑(t⁻¹) : R)
      (congrArg Units.val ht) (Units.inv_mul t) (Units.mul_inv t) (congrArg Units.val hd)
  refine mul_right_cancel (show r * (a * c) = 1 * (a * c) from ?_)
  rw [← hr, comm, one_mul]

inductive Letter
  | ref | A | C | T | D | E | F | G | H | R

open Letter

/-- The 17 specific ordered triples used for the 922-vertex graph. -/
inductive Check : Letter → Letter → Letter → Prop
  | aRef : Check A ref A
  | cRef : Check C ref C
  | tRef : Check T ref T
  | dRef : Check D ref D
  | refA : Check ref A A
  | refC : Check ref C C
  | refT : Check ref T T
  | refD : Check ref D D
  | aad : Check A A D
  | ate : Check A T E
  | tde : Check T D E
  | cdh : Check C D H
  | dch : Check D C H
  | acf : Check A C F
  | cag : Check C A G
  | gRef : Check G ref G
  | grf : Check G R F

/-- Normalize the two reference maps and eliminate all intermediate words. -/
theorem reference_eq (K : Type*) [Field K] {S : Type*} [Ring S]
    [Algebra K S] [FiniteDimensional K S]
    (x y z : Letter → Sˣ) (tests : ∀ i j k, Check i j k → z k = y j * x i) :
    y ref = y R := by
  let X := fun i => (x ref)⁻¹ * x i
  let Y := fun i => (x ref)⁻¹ * ((y ref)⁻¹ * (y i * x ref))
  let Z := fun i => (x ref)⁻¹ * ((y ref)⁻¹ * z i)
  have law (i j k) (h : Check i j k) : Z k = Y j * X i := by
    simp [Z, Y, X, tests i j k h, mul_assoc]
  have iX : X ref = 1 := inv_mul_cancel _
  have iY : Y ref = 1 := by simp [Y]
  have eqX (i) (h : Check i ref i) : Z i = X i := by
    rw [law i ref i h, iY, one_mul]
  have eqY (i) (h : Check ref i i) : Z i = Y i := by
    rw [law ref i i h, iX, mul_one]
  have eA : Y A = X A := (eqY A .refA).symm.trans (eqX A .aRef)
  have eT : Y T = X T := (eqY T .refT).symm.trans (eqX T .tRef)
  have eC : Y C = X C := (eqY C .refC).symm.trans (eqX C .cRef)
  have d : Z D = X A * X A := by rw [law A A D .aad, eA]
  have ht : X T * X A = X A * X A * X T := by
    rw [← eT, ← law A T E .ate, law T D E .tde, ← eqY D .refD, d, eT]
  have hd : X C * (X A * X A) = X A * X A * X C := by
    rw [← d, ← eC, eqX D .dRef, ← law D C H .dch, law C D H .cdh,
      ← eqY D .refD, eqX D .dRef, eC]
  have hr : X C * X A = Y R * (X A * X C) := by
    rw [← eC, ← law A C F .acf, law G R F .grf, ← eqX G .gRef, law C A G .cag, eA, eC]
  have forced := force_reference K _ _ _ _ ht hd hr
  have same : Y ref = Y R := iY.trans forced.symm
  unfold Y at same
  exact mul_right_cancel (mul_left_cancel (mul_left_cancel same))

end Algebra

section LowerBound

open Letter

variable (K : Type*) [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Jointly injective tests on ordinary and special selector kernels force
the two required references to have identical relations. -/
theorem relations_eq (x y z : Letter → V → V → Prop)
    (hx : ∀ i, HasGraph K (x i)) (hy : ∀ i, HasGraph K (y i))
    (hz : ∀ i, HasGraph K (z i))
    (passing : ∀ i j k, Check i j k → FullTest K (x i) (y j) (z k)) :
    y ref = y R := by
  obtain ⟨a, ha⟩ := Classical.axiomOfChoice hx
  obtain ⟨b, hb⟩ := Classical.axiomOfChoice hy
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice hz
  have same := reference_eq K a b c (fun i j k h =>
    test_composition K _ _ _ _ _ _ (ha i) (hb j) (hc k) (passing i j k h))
  funext u v
  exact propext (by rw [hb, hb, same])

/-- Contradiction for a tight fitting in the coordinates of its four axes. -/
theorem no_tight_model [Nontrivial V]
    (x y z : Letter → (V × V) → (V × V) → Prop)
    (hx : ∀ i, HasGraph K (x i)) (hz : ∀ i, HasGraph K (z i))
    (hy : ∀ i, i ≠ ref → i ≠ R → HasGraph K (y i))
    (r s t w : V → V → Prop)
    (hr : HasGraph K r) (hs : HasGraph K s) (ht : HasGraph K t) (hw : HasGraph K w)
    (first : y ref = aligned r s) (second : y R = crossed t w)
    (passing : ∀ i j k, Check i j k → FullTest K (x i) (y j) (z k)) :
    False := by
  have allY (i) : HasGraph K (y i) := by
    by_cases hi : i = ref
    · rw [hi, first]
      exact aligned_graph K r s hr hs
    by_cases hj : i = R
    · rw [hj, second]
      exact crossed_graph K t w ht hw
    exact hy i hi hj
  have same := relations_eq K x y z hx allY hz passing
  rw [first, second] at same
  exact aligned_ne_crossed K r s t w hr hs hw same

end LowerBound
end RankGap
