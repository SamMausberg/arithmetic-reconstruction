import Arithmetic.Rank.Profiles.GraphProfiles
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# A word in the normal closure of the relators

The lower bound in Theorem 111.4 has a constant that depends on the
word. First choose the constant in the abstract group. The dimension,
the representation and the rank tolerance can then vary.
-/

namespace RankGap.Transfer.NormalGap

open Module Graph922 Profiles

universe u v

variable {K : Type u} [Field K] {V : Type v} [AddCommGroup V]
  [Module K V] [FiniteDimensional K V]

def Small (g : V ≃ₗ[K] V) (d : ℕ) : Prop := Near g.toLinearMap (1 : End K V) d

variable {g f : V ≃ₗ[K] V} {d b : ℕ}

theorem Small.product (hg : Small g d) (hf : Small f b) : Small (g*f) (d+b) := by
  unfold Small at *
  have h := hg.mul hf
  rw [one_mul] at h
  exact h

theorem Small.inverse (h : Small g d) : Small g⁻¹ d := by
  unfold Small at *
  have z : (g⁻¹).toLinearMap * g.toLinearMap = (1 : End K V) := by
    ext x
    exact g.symm_apply_apply x
  have v := h.symm.left (g⁻¹).toLinearMap
  rw [mul_one,z] at v
  exact v

theorem Small.conjugate (h : Small g d) (y : V ≃ₗ[K] V) : Small (y*g*y⁻¹) d := by
  unfold Small at *
  have z : y.toLinearMap * (y⁻¹).toLinearMap = (1 : End K V) := by
    ext x
    exact y.apply_symm_apply x
  have v := (h.left y.toLinearMap).right (y⁻¹).toLinearMap
  rw [mul_one,z] at v
  exact v

variable {G : Type*} [Group G] {S : Set G} {w : G}

/-- Each conjugate or inverse of a relator costs at most d. -/
theorem normal_bound (hw : w ∈ Subgroup.normalClosure S) :
    ∃ c : ℕ, ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (ρ : G →* (V ≃ₗ[K] V)) (d : ℕ),
      (∀ r ∈ S, Small (ρ r) d) → Small (ρ w) (c*d) := by
  change w ∈ Subgroup.closure (Group.conjugatesOfSet S) at hw
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨r,hr,conj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨y,rfl⟩ := isConj_iff.mp conj
    refine ⟨1,?_⟩
    intro K _ V _ _ _ ρ d h
    rw [one_mul,map_mul,map_mul,map_inv]
    exact (h r hr).conjugate (ρ y)
  | one =>
    refine ⟨0,?_⟩
    intro K _ V _ _ _ ρ d _
    rw [map_one,zero_mul]
    exact Near.refl (1 : End K V)
  | mul x y _ _ hx hy =>
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    refine ⟨a+b,?_⟩
    intro K _ V _ _ _ ρ d h
    rw [map_mul,add_mul]
    exact (ha K V ρ d h).product (hb K V ρ d h)
  | inv x _ hx =>
    obtain ⟨a,ha⟩ := hx
    refine ⟨a,?_⟩
    intro K _ V _ _ _ ρ d h
    rw [map_inv]
    exact (ha K V ρ d h).inverse

/-- The doubled commutator used to test a swap in (111.1). -/
def test (u w b : G) : G :=
  let a := u*w*u⁻¹*w⁻¹
  a*b*a*b⁻¹

theorem Small.test_bound (hw : Small g d) (u b : V ≃ₗ[K] V) :
    Small (test u g b) (4*d) := by
  have h := (hw.conjugate u).product hw.inverse
  have f := h.product (h.conjugate b)
  unfold test
  dsimp only
  rw [show 4*d=d+d+(d+d) by omega]
  simpa only [mul_assoc] using f

/-- Compress R-I to the first half. The corresponding corner is -I. -/
theorem swap_bound {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
    (a : Vertex K H V) {R : End K V} (off : a.L ∘ₗ R ∘ₗ a.Q = 0)
    (h : Near R 1 d) : finrank K H ≤ d := by
  have v := (h.symm.pre a.Q).post a.L
  have one : a.L ∘ₗ (1 : End K V) ∘ₗ a.Q = (1 : End K H) := by
    ext x
    exact a.diag x
  rw [one,off,Near,sub_zero,rk_one] at v
  exact v

/-- The same c works for every assignment of the letters. The two
tolerances allow separate errors in the relators and in the final swap. -/
theorem trivial_word (hw : w ∈ Subgroup.normalClosure S) :
    ∃ c : ℕ, ∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V]
      [FiniteDimensional K V] (H : Type v) [AddCommGroup H] [Module K H] [FiniteDimensional K H]
      (ρ : G →* (V ≃ₗ[K] V)) (u b : V ≃ₗ[K] V) (a : Vertex K H V) (R : End K V)
      (d e : ℕ), (∀ r ∈ S, Small (ρ r) d) → (a.L ∘ₗ R ∘ₗ a.Q = 0) →
        Near R (test u (ρ w) b).toLinearMap e → finrank K H ≤ 4*(c*d) + e := by
  obtain ⟨c,hc⟩ := normal_bound.{u,v,_} hw
  refine ⟨c,?_⟩
  intro K _ V _ _ _ H _ _ _ ρ u b a R d e rel off tested
  have h := (hc K V ρ d rel).test_bound u b
  unfold Small at h
  rw [add_comm]
  exact swap_bound a off (tested.trans h)

/-- A linear lower bound on the excess rules out equality at eight. -/
theorem value_gap {α : Type*} [Fintype α] (K : Type*) [Field K] (G : SimpleGraph α)
    {c : ℕ} (hc : 0 < c)
    (h : ∀ n : ℕ, 0 < n → ∀ r ∈ rankSet K G n, c*(8*n)+n ≤ c*r) :
    (8 : ℝ) + 1/c ≤ fractionalHaemers K G := by
  apply le_csInf (ratios_nonempty K G)
  rintro _ ⟨n,hn,r,hr,rfl⟩
  have bnd : (c : ℝ)*(8*n)+n ≤ (c : ℝ)*r := by exact_mod_cast h n hn r hr
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < n),add_mul,div_mul_eq_mul_div,
      one_mul,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity : (0 : ℝ) < c)]
  nlinarith


/-- The difference of two permutation operators factors through the
coordinates where the two permutations differ. -/
theorem perm_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : Type*) [Field K] (p q : Equiv.Perm ι) :
    let M : End K (ι → K) := LinearMap.pi fun i =>
      (LinearMap.proj (p i) : (ι → K) →ₗ[K] K) - LinearMap.proj (q i)
    rk M ≤ (Finset.univ.filter fun i => p i ≠ q i).card := by
  intro M
  let s := Finset.univ.filter fun i => p i ≠ q i
  let U : (ι → K) →ₗ[K] (s → K) := LinearMap.pi fun i => LinearMap.proj i.val
  have h : LinearMap.ker (U ∘ₗ M) ≤ LinearMap.ker M := by
    intro x hx
    rw [LinearMap.mem_ker]
    funext i
    by_cases he : p i = q i
    · change x (p i) - x (q i) = 0
      rw [he,sub_self]
    · exact congrFun (LinearMap.mem_ker.mp hx) ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  have step : rk M ≤ rk (U ∘ₗ M) := by
    have f := rk_null (U ∘ₗ M)
    have g := rk_null M
    have k := Submodule.finrank_mono h
    omega
  have e := step.trans (rk_codomain (U ∘ₗ M))
  simpa only [Module.finrank_pi,Fintype.card_coe] using e

/-- A sequence of fits of arbitrarily small relative excess suffices.
No modulus of convergence of the witnesses is used. -/
theorem value_eight {α : Type*} [Fintype α] (K : Type*) [Field K] (G : SimpleGraph α)
    (anchors : ∀ n : ℕ, 0 < n → ∀ r ∈ rankSet K G n, 8*n ≤ r)
    (fits : ∀ t : ℕ, 0 < t → ∃ n e : ℕ, t*e < n ∧ 8*n + e ∈ rankSet K G n) :
    fractionalHaemers K G = 8 := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨t,ht⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
    obtain ⟨n,e,he,hr⟩ := fits (t+1) (Nat.succ_pos _)
    have hn : 0 < n := by omega
    have nn : (0 : ℝ) < n := by positivity
    have le := value_le hn hr
    have e1 : (e : ℝ)/n < 1/((t:ℝ)+1) := by
      rw [div_lt_div_iff₀ nn (by positivity),one_mul,mul_comm]
      exact_mod_cast he
    have e2 : (↑(8*n+e) : ℝ)/n = 8+e/n := by
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_div,mul_div_cancel_right₀ _ nn.ne']
    rw [e2] at le
    linarith
  · apply le_csInf (ratios_nonempty K G)
    rintro _ ⟨n,hn,r,hr,rfl⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < n)]
    exact_mod_cast anchors n hn r hr

end RankGap.Transfer.NormalGap
