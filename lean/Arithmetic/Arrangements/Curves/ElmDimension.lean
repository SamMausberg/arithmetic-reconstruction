import Arithmetic.Arrangements.Curves.ElmPole

/-! Dimension counts for the truncated sections. -/
noncomputable section
namespace Elm
open Polynomial Module WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
variable {K : Type} [Field K] [Cubic K]

theorem limits (x y : WithBot ℕ) {d : ℕ} (hd : 1 ≤ d) :
    max (2 • x) (2 • y + 3) ≤ d ↔ x < ↑(d/2+1) ∧ y < ↑((d-1)/2) := by
  rw [max_le_iff,two_nsmul,two_nsmul]
  apply and_congr
  · cases x with
    | bot => simp only [WithBot.bot_add,bot_le,Nat.cast_withBot,WithBot.bot_lt_coe]
    | coe x =>
      rw [←WithBot.coe_add, Nat.cast_withBot,WithBot.coe_le_coe,Nat.cast_withBot,WithBot.coe_lt_coe]
      omega
  · cases y with
    | bot => simp only [WithBot.bot_add,bot_le,Nat.cast_withBot,WithBot.bot_lt_coe]
    | coe y =>
      have h : ((3:ℕ) : WithBot ℕ) = 3 := rfl
      rw [←WithBot.coe_add,←h,Nat.cast_withBot,←WithBot.coe_add,Nat.cast_withBot,WithBot.coe_le_coe,
        Nat.cast_withBot,WithBot.coe_lt_coe]
      omega

theorem within (p q : K[X]) {d : ℕ} (hd : 1 ≤ d) :
    comb p q ∈ plain K d ↔ p ∈ degreeLT K (d/2+1) ∧ q ∈ degreeLT K ((d-1)/2) := by
  rw [plain_iff,pole_comb,limits _ _ hd,mem_degreeLT,mem_degreeLT]

def write (d : ℕ) (hd : 1 ≤ d) :
    (degreeLT K (d/2+1)) × (degreeLT K ((d-1)/2)) →ₗ[K] plain K d where
  toFun x := ⟨comb x.1 x.2,(within _ _ hd).mpr ⟨x.1.property,x.2.property⟩⟩
  map_add' _ _ := Subtype.ext (comb_add ..)
  map_smul' _ _ := Subtype.ext (comb_smul ..)

theorem write_bijective {d : ℕ} (hd : 1 ≤ d) : Function.Bijective (write (K:=K) d hd) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    have e : comb (a : K[X]) b = 0 := congrArg Subtype.val h
    have hab := smul_basis_eq_zero e
    exact Prod.ext (Subtype.ext hab.1) (Subtype.ext hab.2)
  · rintro ⟨u,hu⟩
    obtain ⟨p,q,rfl⟩ := split u
    obtain ⟨hp,hq⟩ := (within _ _ hd).mp hu
    exact ⟨(⟨p,hp⟩,⟨q,hq⟩),rfl⟩

def format (K : Type) [Field K] [Cubic K] {d : ℕ} (hd : 1 ≤ d) :
    (plain K d) ≃ₗ[K] (Fin (d/2+1) → K) × (Fin ((d-1)/2) → K) :=
  (LinearEquiv.ofBijective _ (write_bijective hd)).symm.trans
    ((degreeLTEquiv K _).prodCongr (degreeLTEquiv K _))

instance finite_plain (K : Type) [Field K] [Cubic K] (d : ℕ) : Module.Finite K (plain K d) := by
  by_cases hd : 1 ≤ d
  · exact Module.Finite.of_injective _ (format K hd).injective
  · have h : plain K d ≤ plain K 1 := fun x hx =>
      (plain_iff _ _).mpr (((plain_iff _ _).mp hx).trans (by
        rw [Nat.cast_withBot,Nat.cast_withBot, WithBot.coe_le_coe]; omega))
    letI : Module.Finite K (plain K 1) :=
      Module.Finite.of_injective _ (format K (d:=1) (by decide)).injective
    exact Module.Finite.of_injective _ (Submodule.inclusion_injective h)

instance finite_pointed (p : Dot K) (d : ℕ) : Module.Finite K (pointed p d) :=
  Module.Finite.of_injective _ (Submodule.inclusion_injective
    (show pointed p d ≤ plain K (d+1) from inf_le_left))

theorem dim_plain (K : Type) [Field K] [Cubic K] {d : ℕ} (hd : 1 ≤ d) : finrank K (plain K d) = d := by
  rw [(format K hd).finrank_eq,finrank_prod]
  simp
  omega

theorem pole_scalar (a : K) (n : ℕ) : pole (c a) ≤ (n : WithBot ℕ) :=
  (pole_const _).trans (by rw [Nat.cast_withBot]; exact WithBot.coe_le_coe.mpr (Nat.zero_le _))

def atDot (p : Dot K) (d : ℕ) : plain K (d+1) →ₗ[K] K :=
  (ev p).toLinearMap.comp (plain K (d+1)).subtype

def toKernel (p : Dot K) (d : ℕ) : pointed p d ≃ₗ[K] LinearMap.ker (atDot p d) where
  toFun x := ⟨⟨x.val,x.property.1⟩,x.property.2⟩
  invFun x := ⟨x.val.val,x.val.property,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_pointed (p : Dot K) (d : ℕ) : finrank K (pointed p d) = d := by
  have hs : Function.Surjective (atDot p d) := fun a => ⟨⟨c a,pole_scalar a (d+1)⟩,ev_c p a⟩
  have h := (atDot p d).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,dim_plain K (by omega)] at h
  rw [(toKernel p d).finrank_eq]
  omega

end Elm
