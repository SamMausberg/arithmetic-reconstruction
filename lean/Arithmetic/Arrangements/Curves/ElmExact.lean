import Arithmetic.Arrangements.Curves.ElmHom

/-! Restriction along an exact sequence, including targets of
arbitrary dimension over the ground field. -/
noncomputable section
namespace Elm
open Orbit Module LinearMap
variable {K : Type} [Field K]

theorem factor_ker {A B C D : Type}
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [AddCommGroup D] [Module K D]
    {s : A →ₗ[K] B} {j : B →ₗ[K] C} (h : Short s j)
    (p : B →ₗ[K] D) (hp : p.comp s = 0) :
    ∃ q : C →ₗ[K] D, ∀ x, q (j x) = p x := by
  obtain ⟨r,hr⟩ := j.exists_rightInverse_of_surjective (range_eq_top.mpr h.onto)
  refine ⟨p.comp r,fun x => ?_⟩
  have hz : j (r (j x) - x) = 0 := by
    rw [map_sub,← comp_apply,hr,id_apply,sub_self]
  obtain ⟨a,ha⟩ := (h.middle _).mp hz
  change p (r (j x)) = p x
  rw [← sub_eq_zero,←map_sub,←ha,←comp_apply,hp,zero_apply]

variable {L : Type} [CommRing L] [Algebra K L]
  {V W : Type} [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]
  {A B C : Rep K} (X : Fin 3 → V →ₗ[L] W) (S : Extn A B C)

theorem inj_injective : Function.Injective (inj X S) := by
  intro p q h
  have ha : p.val.1.comp S.j = q.val.1.comp S.j :=
    congrArg (fun u => u.val.1) h
  have hb : p.val.2.comp S.p = q.val.2.comp S.p :=
    congrArg (fun u => u.val.2) h
  apply Subtype.ext
  apply Prod.ext
  · apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := S.source.onto x
    exact LinearMap.congr_fun ha a
  · apply LinearMap.ext
    intro x
    obtain ⟨a,rfl⟩ := S.target.onto x
    exact LinearMap.congr_fun hb a

theorem ker_res : LinearMap.ker (res X S) = LinearMap.range (inj X S) := by
  ext f
  rw [mem_ker,mem_range]
  constructor
  · intro h
    obtain ⟨p,hp⟩ := factor_ker S.source f.val.1 (congrArg (fun m => m.val.1) h)
    obtain ⟨q,hq⟩ := factor_ker S.target f.val.2 (congrArg (fun m => m.val.2) h)
    have h' (i : Fin 3) (x : C.S) : q (C.arrow i x) = X i (p x) := by
      obtain ⟨a,rfl⟩ := S.source.onto x
      rw [←S.right,hq,hp,f.property]
    exact ⟨⟨(p,q),h'⟩,Subtype.ext (Prod.ext (LinearMap.ext hp) (LinearMap.ext hq))⟩
  · rintro ⟨p,rfl⟩
    refine Subtype.ext (Prod.ext (LinearMap.ext fun a => ?_) (LinearMap.ext fun b => ?_))
    · change p.val.1 (S.j (S.s a)) = 0
      rw [(S.source.middle _).mpr ⟨a,rfl⟩,map_zero]
    · change p.val.2 (S.p (S.t b)) = 0
      rw [(S.target.middle _).mpr ⟨b,rfl⟩,map_zero]

section
variable (Y : Rep K)

def h (A Y : Rep K) := finrank K (Hom A Y.arrow)

theorem h_both (A B : Rep K) : h (A.both B) Y = h A Y + h B Y := by
  unfold h
  rw [(parts _ _ _).finrank_eq,finrank_prod]

include S in
theorem h_bound : h B Y ≤ h A Y + h C Y := by
  have hr := (res Y.arrow S).finrank_range_add_finrank_ker
  rw [ker_res,finrank_range_of_inj (inj_injective _ _)] at hr
  unfold h
  rw [← hr]
  exact Nat.add_le_add_right (Submodule.finrank_le _) _

theorem h_surj (he : h B Y = h A Y + h C Y) : Function.Surjective (res Y.arrow S) := by
  have hr := (res Y.arrow S).finrank_range_add_finrank_ker
  rw [ker_res,finrank_range_of_inj (inj_injective _ _)] at hr
  unfold h at he
  exact range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by omega))

theorem h_iso (e : A.Iso B) : h A Y = h B Y := (by_iso Y.arrow e).some.finrank_eq
end
end Elm
