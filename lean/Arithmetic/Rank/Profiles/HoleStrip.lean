import Arithmetic.Rank.Profiles.NCBlocks

/-!
A common output strip with independent private row blocks.
The diagonal bound allows arbitrary finite-dimensional domain and
codomain spaces. All ranks are over the original field.
-/
noncomputable section
namespace IndependentHoles
open RankGap.Transfer Module LinearMap
variable {K I V W U : Type} [Field K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U] [Module K U]

def diagonal (S : I → V →ₗ[K] U) : (I → V) →ₗ[K] (I → U) :=
  LinearMap.pi fun i => (S i).comp (LinearMap.proj i)

variable [Fintype I]

def strip (Z : I → V →ₗ[K] W) (S : I → V →ₗ[K] U) :
    (I → V) →ₗ[K] W × (I → U) :=
  (∑ i, (Z i).comp (LinearMap.proj i)).prod (diagonal S)

theorem strip_apply (Z : I → V →ₗ[K] W) (S : I → V →ₗ[K] U) (x : I → V) :
    strip Z S x = (∑ i, Z i (x i), fun i => S i (x i)) := by
  apply Prod.ext
  · change (∑ i, (Z i).comp (LinearMap.proj i)) x = ∑ i, Z i (x i)
    simp only [LinearMap.sum_apply,comp_apply,proj_apply]
  · rfl

theorem diagonal_rank [FiniteDimensional K V] (S : I → V →ₗ[K] U) :
    rk (diagonal S) = ∑ i, rk (S i) := by
  let P := (i : I) → LinearMap.range (S i)
  let f : P →ₗ[K] (I → U) :=
    LinearMap.pi fun i => (LinearMap.range (S i)).subtype.comp (LinearMap.proj i)
  have h : LinearMap.range (diagonal S) = LinearMap.range f := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨fun i => ⟨_,⟨x i,rfl⟩⟩,rfl⟩
    · rintro _ ⟨y,rfl⟩
      have hx (i : I) : ∃ x, S i x = (y i).val := (y i).property
      choose x hx using hx
      exact ⟨x,funext hx⟩
  have hi : Function.Injective f := by
    intro x y eq
    exact funext fun i => Subtype.ext (congrFun eq i)
  unfold rk
  rw [h,LinearMap.finrank_range_of_inj hi]
  exact finrank_pi_fintype K

theorem image_dim [FiniteDimensional K V] (A : Submodule K V) (f : V →ₗ[K] W) :
    finrank K (A.map f) + finrank K (A ⊓ ker f : Submodule K V) = finrank K A := by
  have h := (f.comp A.subtype).finrank_range_add_finrank_ker
  rw [range_comp, Submodule.range_subtype, ker_comp,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype] at h
  exact h

/-- The common strip still receives the image of Z i on the kernel of S i
after all private outputs have been set to zero. -/
theorem strip_lower [FiniteDimensional K V] [FiniteDimensional K W]
    [FiniteDimensional K U] (Z : I → V →ₗ[K] W) (S : I → V →ₗ[K] U) (i : I) :
    rk (Z i) + ∑ j, rk (S j) ≤ rk (strip Z S) + rk (S i) := by
  classical
  let p := LinearMap.snd K W (I → U)
  let f := strip Z S
  let A := (ker (S i)).map (Z i)
  let e : A →ₗ[K] W × (I → U) := (LinearMap.inl K W (I → U)).comp A.subtype
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Prod.fst h)
  have inc : LinearMap.range e ≤ LinearMap.range f ⊓ ker p := by
    rintro _ ⟨⟨_,⟨x,hx,rfl⟩⟩,rfl⟩
    refine ⟨⟨Pi.single i x,?_⟩,rfl⟩
    unfold f
    rw [strip_apply]
    apply Prod.ext
    · change (∑ j, Z j ((Pi.single i x : I → V) j)) = Z i x
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    · funext j
      change S j ((Pi.single i x : I → V) j) = 0
      by_cases h : j = i
      · subst j
        simpa using (show S i x = 0 from hx)
      · simp [h]
  have b := Submodule.finrank_mono inc
  rw [LinearMap.finrank_range_of_inj hinj] at b
  have e1 := image_dim (LinearMap.range f) p
  have hpf : p.comp f = diagonal S := rfl
  rw [← LinearMap.range_comp,hpf] at e1
  have e2 := diagonal_rank S
  have e3 := image_dim (ker (S i)) (Z i)
  have e4 := Submodule.finrank_mono (show ker (S i) ⊓ ker (Z i) ≤ ker (Z i) from inf_le_right)
  have e5 := rk_null (Z i)
  have e6 := rk_null (S i)
  unfold A f at b
  unfold f at e1
  unfold rk at *
  omega

theorem paid [FiniteDimensional K V] [FiniteDimensional K W] [FiniteDimensional K U]
    (Z : I → V →ₗ[K] W) (S : I → V →ₗ[K] U) (d m : ℕ)
    (hc : Fintype.card I = d + 1) (h : ∀ i, m ≤ rk (Z i) + d * rk (S i)) :
    m ≤ rk (strip Z S) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => rk (S j))
    Finset.univ_nonempty
  have hs := Finset.sum_le_sum hi
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul,hc,Nat.succ_mul] at hs
  have hl := strip_lower Z S i
  have he := h i
  omega

theorem strip_equal (Z : V →ₗ[K] W) (S : I → V →ₗ[K] U)
    (h : ∀ i, S i = 0) [FiniteDimensional K W] [FiniteDimensional K U] :
    rk (strip (fun _ => Z) S) ≤ rk Z := by
  let a : (I → V) →ₗ[K] V := ∑ i, LinearMap.proj i
  let b := LinearMap.inl K W (I → U)
  have he : strip (fun _ => Z) S = b.comp (Z.comp a) := by
    apply LinearMap.ext
    intro x
    rw [strip_apply]
    change _ = (Z (a x),0)
    simp [a,LinearMap.sum_apply,map_sum,h]
    rfl
  rw [he]
  exact (rk_comp_right _ _).trans (rk_comp_left _ _)

end IndependentHoles
