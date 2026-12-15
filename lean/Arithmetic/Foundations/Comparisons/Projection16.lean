import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Common restrictions and common projections

Lemma 2.2 of *Inverting a tournament*, also used in *How far apart
are two bases?*. The exact identity's two correction terms are the
rank on the full agreement space and the codimension of the sum of
the two kernels. Only the source needs to be finite dimensional.
-/

namespace Projection16

open Module LinearMap
variable {F V W Z : Type*} [DivisionRing F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
  [AddCommGroup Z] [Module F Z]

/-- We state rank inequalities additively, with no truncated subtraction. -/
noncomputable def rk (S : V →ₗ[F] W) : ℕ := finrank F (range S)

variable (S T : V →ₗ[F] W)

lemma common_kernel : ker (S - T) ⊓ ker S = ker S ⊓ ker T := by
  ext x
  simp only [Submodule.mem_inf, mem_ker, sub_apply, sub_eq_zero]
  exact ⟨fun ⟨h, hs⟩ => ⟨hs, h.symm.trans hs⟩, fun ⟨hs, ht⟩ => ⟨hs.trans ht.symm, hs⟩⟩

variable [FiniteDimensional F V]

theorem identity :
    rk (S - T) + finrank F ((ker (S - T)).map S) +
      finrank F (V ⧸ (ker S ⊔ ker T)) = rk S + rk T := by
  have h := finrank_range_add_finrank_ker (S.domRestrict (ker (S - T)))
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_eq, Submodule.range_subtype, common_kernel] at h
  have := finrank_range_add_finrank_ker S
  have := finrank_range_add_finrank_ker T
  have := finrank_range_add_finrank_ker (S - T)
  have := (ker S).finrank_sup_add_finrank_inf_eq (ker T)
  have := (ker S ⊔ ker T : Submodule F V).finrank_quotient_add_finrank
  unfold rk
  omega

/-- The common image inequality for any subspace and any target map. -/
theorem common_image (U : Submodule F V) (Q : W →ₗ[F] Z)
    (hU : ∀ x ∈ U, S x = T x) (hQ : Q.comp S = Q.comp T) :
    rk (S - T) + finrank F (U.map S) + rk (Q.comp S) ≤ rk S + rk T := by
  have hsub : U ≤ ker (S - T) := by
    intro x hx
    exact mem_ker.mpr (sub_eq_zero.mpr (hU x hx))
  have hmap := Submodule.finrank_mono (Submodule.map_mono (f := S) hsub)
  have hsup : ker S ⊔ ker T ≤ ker (Q.comp S) := by
    apply sup_le
    · intro x hx
      simp only [mem_ker, comp_apply, mem_ker.mp hx, map_zero]
    · rw [hQ]
      intro x hx
      simp only [mem_ker, comp_apply, mem_ker.mp hx, map_zero]
  have hp : rk (Q.comp S) ≤ finrank F (V ⧸ (ker S ⊔ ker T)) := by
    have := Submodule.finrank_mono hsup
    have := finrank_range_add_finrank_ker (Q.comp S)
    have := (ker S ⊔ ker T : Submodule F V).finrank_quotient_add_finrank
    unfold rk
    omega
  have := identity S T
  omega

/-- If a comparison map costs at most the two common ranks, subtracting
it does not increase rank. -/
theorem cancellation (U : Submodule F V) (Q : W →ₗ[F] Z)
    (hU : ∀ x ∈ U, S x = T x) (hQ : Q.comp S = Q.comp T)
    (hT : rk T ≤ finrank F (U.map S) + rk (Q.comp S)) :
    rk (S - T) ≤ rk S := by
  have := common_image S T U Q hU hQ
  omega

/-- The application to rank distance in Theorem 1.1 of *How far
apart are two bases?*. In that application the two correction ranks
coincide. -/
theorem closer (P : V →ₗ[F] W) (U : Submodule F V) (Q : W →ₗ[F] Z)
    (hU : ∀ x ∈ U, S x = T x) (hQ : Q.comp S = Q.comp T)
    (hT : rk (T - P) ≤ finrank F (U.map (S - P)) + rk (Q.comp (S - P))) :
    rk (S - T) ≤ rk (S - P) := by
  have hsub : ∀ x ∈ U, (S - P) x = (T - P) x := by
    intro x hx
    simp only [sub_apply, hU x hx]
  have hp : Q.comp (S - P) = Q.comp (T - P) := by
    rw [comp_sub, comp_sub, hQ]
  simpa only [sub_sub_sub_cancel_right] using
    cancellation (S - P) (T - P) U Q hsub hp hT

end Projection16
