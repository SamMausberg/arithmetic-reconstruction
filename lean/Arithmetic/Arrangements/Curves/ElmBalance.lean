import Arithmetic.Arrangements.Curves.ElmSplit

/-! Equality on a finite family of probes is compatible with common
summands. Here the family runs over all finite modules of an affine algebra. -/
noncomputable section
namespace Elm.Affine
open Orbit Module LinearMap
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {A B C : Rep K}

def copiesWith (A W : Rep K) : ℕ → Rep K
  | 0 => W
  | n+1 => A.both (copiesWith A W n)

theorem copies_cl (A W : Rep K) (k : ℕ) :
    cl (copiesWith A W k) = k • cl A + cl W := by
  induction k with
  | zero => simp [copiesWith]
  | succ k ih => rw [copiesWith,cl_both,ih,succ_nsmul]; abel

theorem copies_h (A W X : Rep K) (k : ℕ) :
    h (copiesWith A W k) X = k * h A X + h W X := by
  induction k with
  | zero => simp [copiesWith]
  | succ k ih => rw [copiesWith,h_both,ih,Nat.succ_mul]; omega

variable (x : Fin 3 → R)
def EqualTests (A B : Rep K) (x : Fin 3 → R) [Algebra K R] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower K R V]
    [Module.Finite K V], finrank K (Hom A (act x K V)) = finrank K (Hom B (act x K V))

def probe (K V : Type) [Field K] [Algebra K R] [AddCommGroup V] [Module K V]
    [Module R V] [IsScalarTower K R V] [Module.Finite K V] : Rep K where
  S := V
  T := V
  arrow := act x K V

theorem same {D W M L : Rep K} {k : ℕ} (S : Extn D M L)
    (hm : cl M = cl D + (k • cl A + cl W)) (hl : cl L = k • cl B + cl W)
    (he : EqualTests A B x) : OnFinite S x := by
  intro V _ _ _ _ _
  let X := probe x K V
  have hi : h A X = h B X := he V
  rw [← copies_cl,←cl_both,cl_eq] at hm
  rw [← copies_cl,cl_eq] at hl
  apply h_surj S X
  rw [h_iso X hm,h_iso X hl,h_both,copies_h,copies_h,hi]

theorem balance [Algebra.FiniteType K R] (k : ℕ) (he : EqualTests A B x)
    (hp : Pre (k • cl A) (k • cl B)) :
    ∃ W : Rep K, Nonempty (H x (copiesWith A W k) ≃ₗ[R] H x (copiesWith B W k)) := by
  obtain ⟨D,M,L,z,⟨S⟩,hm,hl⟩ := hp
  obtain ⟨Z,rfl⟩ := exists_rep z
  obtain ⟨t⟩ := split S x (same x S hm hl he)
  let W := Z.both D
  have hi : (copiesWith A W k).Iso M := cl_eq.mp (by
    rw [copies_cl,hm,show cl W = _ from cl_both Z D]; abel)
  have hj : (L.both D).Iso (copiesWith B W k) := cl_eq.mp (by
    rw [copies_cl,cl_both,hl,show cl W = _ from cl_both Z D,add_assoc])
  obtain ⟨i⟩ := by_iso (act x R R) hi
  obtain ⟨j⟩ := by_iso (act x R R) hj
  exact ⟨W,⟨i.trans (t.trans ((parts (act x R R) L D).symm.trans j))⟩⟩

end Elm.Affine
