import Arithmetic.Readers.StorageSix

/-!
Application of the six-edge construction to a four-reader arrangement.
The residual kernels lie in H, the kernel of the joint triple data.
-/
noncomputable section
namespace ExactStorage

section Geometry
variable {L : Type*} [Lattice L] (H A B D E : L)

/-- Kernel of the pair AB restricted to H. -/
def residual (H A B : L) := H ⊓ (A ⊔ B)

lemma residual_swap : residual H A B = residual H B A := by
  unfold residual; rw [sup_comm]

lemma near_meet_triple : near A B D E ⊓ (B ⊔ D ⊔ E) = deep A B D E := by
  unfold deep near cross
  order

lemma near_join_deep [IsModularLattice L] :
    A ⊔ deep A B D E = near A B D E := by
  have h : A ≤ near A B D E := by unfold near cross; order
  rw [← near_meet_triple, inf_comm, ←sup_inf_assoc_of_le _ h]
  apply inf_eq_right.mpr
  unfold near cross
  order

lemma residual_pool : residual H A B ⊓ residual H A D ⊓ residual H A E =
    H ⊓ pool A B D E := by
  unfold residual pool
  order

end Geometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {H A B D E : Submodule K V}

lemma residual_rank (e : H = deep A B D E) :
    rd H - rd (residual H A B) = share A B D E := by
  have p := rd_modular (A ⊔ B) H
  rw [e, deep_join_pair, inf_comm] at p
  rw [e, residual, share]
  linarith only [p]

lemma sub_rank (e : H = deep A B D E) {X : Submodule K V}
    (lo : A ≤ X) (hi : X ≤ near A B D E) :
    rd H - rd (H ⊓ X) = rd (near A B D E) - rd X := by
  have h : A ⊔ H = near A B D E := by rw [e,near_join_deep]
  have j : H ⊔ X = near A B D E := by order
  have p := rd_modular H X
  rw [j] at p
  linarith only [p]

lemma residual_join (e : H = deep A B D E) :
    residual H A B ⊔ residual H A D = H := by
  have s : A ≤ (A ⊔ B) ⊓ (A ⊔ D) := le_inf le_sup_left le_sup_left
  have t : (A ⊔ B) ⊓ (A ⊔ D) ≤ near A B D E := by unfold near cross; order
  have q := sub_rank e s t
  rw [rd_two_pairs A B D E] at q
  have p := rd_modular (residual H A B) (residual H A D)
  rw [show residual H A B ⊓ residual H A D =
      H ⊓ ((A ⊔ B) ⊓ (A ⊔ D)) by unfold residual; order] at p
  have a := residual_rank e
  have b := residual_rank (e.trans (deep23 A B D E))
  have same : rd (residual H A B ⊔ residual H A D) = rd H := by linarith only [p,q,a,b]
  apply Submodule.eq_of_le_of_finrank_eq (sup_le inf_le_left inf_le_left)
  unfold rd at same
  exact_mod_cast same

lemma residual_trio (e : H = deep A B D E) :
    Trio H (residual H A B) (residual H A D) (residual H A E) :=
  ⟨residual_join e, residual_join (e.trans (deep34 A B D E)),
    residual_join ((e.trans (deep23 A B D E)).trans (deep34 A D B E))⟩

lemma residual_gap (e : H = deep A B D E) :
    gap H (residual H A B) (residual H A D) (residual H A E) =
      (defectN A B D E : ℝ) := by
  rw [gap,residual_rank e, residual_rank (e.trans (deep23 A B D E)),
    residual_rank ((e.trans (deep34 A B D E)).trans (deep23 A B E D)),
    residual_pool, sub_rank e (le_pool _ _ _ _) (pool_le_near _ _ _ _),
    defectN_cast,defect]

lemma pair_budget (e : H = deep A B D E)
    {n : ℕ} (h : n ≤ max (defectN A B D E) (defectN B A D E)) :
    rd (residual H A B) + n ≤ rd H := by
  have p : (n : ℝ) ≤ (shareN A B D E : ℝ) := by
    exact_mod_cast h.trans (two_defects_le A B D E)
  rw [shareN_cast, ←residual_rank e] at p
  linarith only [p]

/-- A retained kernel for an edge. It enlarges the original kernel
inside H by the chosen number of dimensions. -/
def Retained (H A B P : Submodule K V) : Prop :=
  residual H A B ≤ P ∧ P ≤ H

omit [FiniteDimensional K V] in
lemma Retained.swap {P : Submodule K V} (h : Retained H A B P) : Retained H B A P :=
  ⟨by rw [residual_swap]; exact h.1,h.2⟩

omit [FiniteDimensional K V] in
lemma Grown.retained {P : Submodule K V} {n : ℕ} (h : Grown H (residual H A B) P n) :
    Retained H A B P := ⟨h.lo,h.hi⟩

lemma Grown.codimension {P : Submodule K V} {n : ℕ}
    (h : Grown H (residual H A B) P n) (e : H = deep A B D E) :
    rd H - rd P = share A B D E - n := by
  rw [h.size,←residual_rank e]
  ring

lemma defectN23 (A B D E : Submodule K V) :
    defectN A B D E = defectN A D B E := by
  apply Nat.cast_injective (R := ℝ)
  rw [defectN_cast,defectN_cast,defect23]

lemma defectN34 (A B D E : Submodule K V) :
    defectN A B D E = defectN A B E D := by
  apply Nat.cast_injective (R := ℝ)
  rw [defectN_cast,defectN_cast,defect34]

end ExactStorage
end
