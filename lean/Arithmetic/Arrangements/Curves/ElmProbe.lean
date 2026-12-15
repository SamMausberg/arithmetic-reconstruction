import Arithmetic.Arrangements.Curves.ElmSpan
import Arithmetic.Arrangements.Curves.ElmOrder

/-! Families of probes obtained by letting 1, x and y act on an
arbitrary module over the affine coordinate ring. -/
noncomputable section
namespace Elm
open Orbit Module
variable {K : Type} [Field K] [Cubic K]
  (L V : Type) [CommRing L] [Algebra K L] [AddCommGroup V] [Module K V]
  [Module (R K) V]
  [Module L V] [IsScalarTower K L V] [SMulCommClass (R K) L V]

def family (K : Type) [Field K] [Cubic K] (L V : Type) [CommRing L] [AddCommGroup V]
    [Module (R K) V] [Module L V] [SMulCommClass (R K) L V] (i : Fin 3) : V →ₗ[L] V where
  toFun v := var K i • v
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _

def test (K V : Type) [Field K] [Cubic K] [AddCommGroup V] [Module K V] [Module (R K) V]
    [IsScalarTower K (R K) V] [Module.Finite K V] : Rep K where
  S := V
  T := V
  arrow := family K K V

variable {L V} {S : Spaces K}
abbrev Measurements (S : Spaces K) (L V : Type) [CommRing L] [Algebra K L]
    [AddCommGroup V] [Module K V] [Module (R K) V] [Module L V]
    [IsScalarTower K L V] [SMulCommClass (R K) L V] :=
  Hom (rep S) (family K L V)

variable (m : Measurements S L V)
def null : Submodule K (R K) :=
  (LinearMap.ker (show S.H →ₗ[K] V from m.val.2)).map S.H.subtype

theorem null_iff {x : R K} (hx : x ∈ S.H) :
    x ∈ null m ↔ m.val.2 (⟨x,hx⟩ : S.H) = 0 := by
  constructor
  · rintro ⟨⟨y,hy⟩,he,h⟩
    change y = x at h
    subst y
    exact he
  · exact fun h => ⟨⟨x,hx⟩,h,rfl⟩

def includeAt (S : Spaces K) (u : S.L) : S.H :=
  ⟨u.val,by simpa only [v0,one_mul] using S.carries 0 _ u.property⟩

theorem read (i : Fin 3) (x : S.L) :
    m.val.2 (shift S i x) = var K i • m.val.1 x := m.property i x

theorem identity (x : S.L) : m.val.2 (includeAt S x) = m.val.1 x := by
  have h : shift S 0 x = includeAt S x := Subtype.ext (one_mul _)
  rw [←h,read,v0,one_smul]

theorem null_contains (x : S.L) (h : m.val.1 x = 0) : x.val ∈ null m :=
  (null_iff m (includeAt S x).property).mpr ((identity m x).trans h)

theorem closed : ∀ a ∈ null m, a ∈ S.L → ∀ i, var K i * a ∈ null m := by
  intro a ha hw i
  let x : S.L := ⟨a,hw⟩
  have hz := (null_iff m (includeAt S x).property).mp ha
  have hx : m.val.1 x = 0 := (identity m x).symm.trans hz
  rw [null_iff m (S.carries i a hw)]
  exact (read m i x).trans (by rw [hx,smul_zero])

theorem detect (h : S.H ≤ null m) : m = 0 := by
  have he (x : S.H) : m.val.2 x = 0 := (null_iff m x.property).mp (h x.property)
  refine Subtype.ext (Prod.ext (LinearMap.ext fun x => ?_) (LinearMap.ext he))
  exact (identity m x).symm.trans (he _)

def unit (K : Type) [Field K] [Cubic K] (d : ℕ) : plain K d :=
  ⟨1,(plain_iff _ _).mpr ((pole_one _).le.trans (by exact_mod_cast (Nat.zero_le d)))⟩

variable {d : ℕ}

def atOne (d : ℕ) : Measurements (free K d) L V →ₗ[L] V where
  toFun u := u.val.1 (unit K d)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem one_inj (hd : 2 ≤ d) :
    Function.Injective (atOne (K:=K) (L:=L) (V:=V) d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u h
  exact detect u (free_into _ hd (closed u) (null_contains u (unit K d) h))

variable [IsScalarTower K (R K) V]

def free_map (U : Submodule K (R K)) (v : V) : U →ₗ[K] V where
  toFun x := x.val • v
  map_add' _ _ := add_smul _ _ _
  map_smul' a x := smul_assoc a x.val v

def generated (d : ℕ) (v : V) : Measurements (free K d) L V :=
  ⟨(free_map _ v,free_map _ v),fun i x => mul_smul (var K i) x.val v⟩

def samples (hd : 2 ≤ d) : Measurements (free K d) L V ≃ₗ[L] V :=
  LinearEquiv.ofBijective (atOne d) ⟨one_inj hd,fun v =>
    ⟨generated d v,one_smul (R K) v⟩⟩

theorem h_free [Module.Finite K V] (hd : 2 ≤ d) :
    h (M K d) (test K V) = finrank K V :=
  (samples (K:=K) (L:=K) (V:=V) hd).finrank_eq

end Elm
