import Arithmetic.Arrangements.Orbits.OrbitRelation

/-! Intertwiners into probes with an auxiliary coefficient ring. -/
noncomputable section
namespace Elm
open Orbit Module LinearMap
variable {K L : Type} [Field K] [CommRing L] [Algebra K L]
  {V W : Type} [AddCommGroup V] [Module K V] [Module L V] [IsScalarTower K L V]
  [AddCommGroup W] [Module K W] [Module L W] [IsScalarTower K L W]

def Hom (A : Rep K) (X : Fin 3 → V →ₗ[L] W) :
    Submodule L ((A.S →ₗ[K] V) × (A.T →ₗ[K] W)) where
  carrier := {p | ∀ i x, p.2 (A.arrow i x) = X i (p.1 x)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i x
    simp only [Prod.snd_add,Prod.fst_add,LinearMap.add_apply,map_add,ha i x,hb i x]
  smul_mem' := by
    intro r a ha i x
    simp only [Prod.smul_snd,Prod.smul_fst,LinearMap.smul_apply,ha i x,map_smul]

variable {A B C : Rep K} (X : Fin 3 → V →ₗ[L] W)

def pull (p : A.S →ₗ[K] B.S) (q : A.T →ₗ[K] B.T)
    (h : ∀ i x, q (A.arrow i x) = B.arrow i (p x)) : Hom B X →ₗ[L] Hom A X where
  toFun w := ⟨(w.val.1.comp p,w.val.2.comp q),fun i x => by
    simp only [LinearMap.comp_apply,h,w.property i]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def res (S : Extn A B C) := pull (A:=A) (B:=B) X S.s S.t S.left
def inj (S : Extn A B C) := pull (A:=B) (B:=C) X S.j S.p S.right

def parts (A B : Rep K) : Hom (A.both B) X ≃ₗ[L] Hom A X × Hom B X where
  toFun m := (pull (A:=A) (B:=A.both B) X (inl K _ _) (inl K _ _)
    (by intro i _; exact Prod.ext rfl (map_zero (B.arrow i)).symm) m,
    pull (A:=B) (B:=A.both B) X (inr K _ _) (inr K _ _)
    (by intro i _; exact Prod.ext (map_zero (A.arrow i)).symm rfl) m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m :=
    ⟨(m.1.val.1.coprod m.2.val.1,m.1.val.2.coprod m.2.val.2),fun i ⟨x,y⟩ => by
      change m.1.val.2 (A.arrow i x) + m.2.val.2 (B.arrow i y) =
        X i (m.1.val.1 x + m.2.val.1 y)
      rw [m.1.property,m.2.property,map_add]⟩
  left_inv m := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · apply LinearMap.ext
      rintro ⟨x,y⟩
      exact (map_add m.val.1 (x,0) (0,y)).symm.trans (congrArg m.val.1 (by simp))
    · apply LinearMap.ext
      rintro ⟨x,y⟩
      exact (map_add m.val.2 (x,0) (0,y)).symm.trans (congrArg m.val.2 (by simp))
  right_inv m := by
    apply Prod.ext
    · apply Subtype.ext
      refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
      · exact (congrArg₂ (· + ·) rfl (map_zero m.2.val.1)).trans (add_zero _)
      · exact (congrArg₂ (· + ·) rfl (map_zero m.2.val.2)).trans (add_zero _)
    · apply Subtype.ext
      refine Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext fun x => ?_)
      · exact (congrArg₂ (· + ·) (map_zero m.1.val.1) rfl).trans (zero_add _)
      · exact (congrArg₂ (· + ·) (map_zero m.1.val.2) rfl).trans (zero_add _)

theorem by_iso (h : A.Iso B) : Nonempty (Hom A X ≃ₗ[L] Hom B X) := by
  obtain ⟨s,t,h⟩ := h
  have he (i : Fin 3) (x : B.S) : t.symm (B.arrow i x) = A.arrow i (s.symm x) := by
    apply t.injective
    rw [LinearEquiv.apply_symm_apply,h,s.apply_symm_apply]
  exact ⟨{ toFun := pull (A:=B) (B:=A) X _ _ he
           invFun := pull (A:=A) (B:=B) X _ _ h
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl
           left_inv := by
             intro p
             apply Subtype.ext
             ext <;> simp [pull]
           right_inv := by
             intro p
             apply Subtype.ext
             ext <;> simp [pull] }⟩

end Elm
