import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Abel

/-!
# Three blocks in the tangent test for NT

In the normal form of the two triples the first three coordinates
are the three pair intersections. The remaining two are the common
coordinates for the complementary triples. We identify the *whole*
annihilator, including the pair intersections, and prove the lower
bound on the number of additional scalar tests over any field.
-/

namespace Normals21
noncomputable section
open Module
variable (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
  [AddCommGroup V] [Module K V]
abbrev E := D × D × D × V × V
abbrev Forms := E D V →ₗ[K] E D V →ₗ[K] K

/-- The two sides are identified only for notation. There is no
requirement that a form be symmetric. -/
def A : Set (E D V) := {x | x.2.2.1 = 0 ∧ x.2.2.2.2 = 0}
def B : Set (E D V) := {x | x.2.1 = 0 ∧ x.2.2.2.1 = 0}
def C : Set (E D V) := {x | x.1 = 0 ∧ x.2.2.2.1 = x.2.2.2.2}

def zeroOn (f : Forms K D V) (U : Set (E D V)) :=
  ∀ x ∈ U, ∀ y ∈ U, f x y = 0

def residual : Submodule K (Forms K D V) where
  carrier := {f | zeroOn K D V f (A D V) ∧ zeroOn K D V f (B D V) ∧ zeroOn K D V f (C D V)}
  zero_mem' := by simp [zeroOn]
  add_mem' := by
    rintro f g ⟨u,v,w⟩ ⟨u',v',w'⟩
    exact ⟨fun x hx y hy => by simp [u x hx y hy, u' x hx y hy],
      fun x hx y hy => by simp [v x hx y hy,v' x hx y hy],
      fun x hx y hy => by simp [w x hx y hy,w' x hx y hy]⟩
  smul_mem' := by
    rintro c f ⟨u,v,w⟩
    exact ⟨fun x hx y hy => by simp [u x hx y hy],
      fun x hx y hy => by simp [v x hx y hy],fun x hx y hy => by simp [w x hx y hy]⟩

variable {K D V}
def covers (U W : Set (E D V)) :=
  ∀ x, ∃ u ∈ U, ∃ w ∈ W, x = u + w

lemma coverAB : covers (A D V) (B D V) := by
  rintro ⟨a,b,c,u,v⟩
  exact ⟨(a,b,0,u,0),⟨rfl,rfl⟩,(0,0,c,0,v),⟨rfl,rfl⟩,by simp⟩

lemma coverAC : covers (A D V) (C D V) := by
  rintro ⟨a,b,c,u,v⟩
  exact ⟨(a,b,0,u-v,0),⟨rfl,rfl⟩,(0,0,c,v,v),⟨rfl,rfl⟩,by simp⟩

lemma coverBC : covers (B D V) (C D V) := by
  rintro ⟨a,b,c,u,v⟩
  exact ⟨(a,0,c,0,v-u),⟨rfl,rfl⟩,(0,b,0,u,u),⟨rfl,rfl⟩,by simp⟩

lemma erase (f : Forms K D V) {U W : Set (E D V)} (cov : covers U W)
    (h : zeroOn K D V f U) (k : zeroOn K D V f W) (x : E D V)
    (hx : x ∈ U) (hx' : x ∈ W) (y : E D V) : f x y = 0 ∧ f y x = 0 := by
  obtain ⟨u,hu,w,hw,rfl⟩ := cov y
  simp [h x hx u hu, k x hx' w hw,h u hu x hx,k w hw x hx']

def left (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] : V →ₗ[K] E D V where
  toFun u := (0,0,0,u,0)
  map_add' := by simp
  map_smul' := by simp
def right (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] : V →ₗ[K] E D V where
  toFun v := (0,0,0,0,v)
  map_add' := by simp
  map_smul' := by simp

lemma erase_three (f : residual K D V) (a b c : D) (y : E D V) :
    f.val (a,b,c,0,0) y = 0 ∧ f.val y (a,b,c,0,0) = 0 := by
  obtain ⟨h,k,l⟩ := f.property
  have r := erase f.val coverAB h k (a,0,0,0,0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ y
  have s := erase f.val coverAC h l (0,b,0,0,0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ y
  have t := erase f.val coverBC k l (0,0,c,0,0) ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ y
  rw [show (a,b,c,(0:V),(0:V)) = (a,0,0,0,0) + (0,b,0,0,0) + (0,0,c,0,0) by simp]
  simp only [map_add, LinearMap.add_apply, r.1,r.2,s.1,s.2,t.1,t.2,add_zero,and_self]

def readBlock (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] :
    residual K D V →ₗ[K] (V →ₗ[K] V →ₗ[K] K) where
  toFun f := f.val.compl₁₂ (left K D V) (right K D V)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

lemma canonical (f : residual K D V) (a b c : D) (u v : V)
    (a' b' c' : D) (u' v' : V) :
    f.val (a,b,c,u,v) (a',b',c',u',v') =
    readBlock K D V f u v' - readBlock K D V f v u' := by
  obtain ⟨h,k,l⟩ := f.property
  let L := left K D V
  let R := right K D V
  have z (x y : V) : f.val (L x) (L y) = 0 := h _ ⟨rfl,rfl⟩ _ ⟨rfl,rfl⟩
  have w (x y : V) : f.val (R x) (R y) = 0 := k _ ⟨rfl,rfl⟩ _ ⟨rfl,rfl⟩
  have mem (x : V) : L x + R x ∈ C D V := by simp [L,R,left,right,C]
  have m := l _ (mem v) _ (mem u')
  simp only [map_add,LinearMap.add_apply,z,w,zero_add,add_zero] at m
  have d (i j k : D) (x y : V) : (i,j,k,x,y) = (i,j,k,0,0) + (L x + R y) := by
    simp [L,R,left,right]
  have e (x : E D V) := (erase_three f a' b' c' x).2
  change _ = f.val (L u) (R v') - f.val (L v) (R u')
  rw [d, map_add, LinearMap.add_apply, (erase_three f a b c _).1, zero_add, d a',
    map_add, e, zero_add]
  simp only [map_add, LinearMap.add_apply,z,w,zero_add,add_zero]
  have mm := eq_neg_of_add_eq_zero_left m
  rw [mm]
  abel

lemma injective (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] : Function.Injective (readBlock K D V) := by
  intro f g h
  apply Subtype.ext
  apply LinearMap.ext
  rintro ⟨a,b,c,u,v⟩
  apply LinearMap.ext
  rintro ⟨a',b',c',u',v'⟩
  rw [canonical f, canonical g, h]

lemma surjective (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] : Function.Surjective (readBlock K D V) := by
  intro H
  let p : E D V →ₗ[K] V := {
    toFun := fun x => x.2.2.2.1
    map_add' := by simp
    map_smul' := by simp }
  let q : E D V →ₗ[K] V := {
    toFun := fun x => x.2.2.2.2
    map_add' := by simp
    map_smul' := by simp }
  let f := H.compl₁₂ p q - H.compl₁₂ q p
  have fe (x y : E D V) :
      f x y = H (p x) (q y) - H (q x) (p y) := rfl
  have hf : f ∈ residual K D V := by
    refine ⟨?_,?_,?_⟩
    · intro x hx y hy
      rw [fe, show q x = 0 from hx.2, show q y = 0 from hy.2]
      simp
    · intro x hx y hy
      rw [fe, show p x = 0 from hx.2, show p y = 0 from hy.2]
      simp
    · intro x hx y hy
      rw [fe, show p x = q x from hx.2, show p y = q y from hy.2, sub_self]
  refine ⟨⟨f,hf⟩, ?_⟩
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change H x y - H 0 0 = H x y
  simp

theorem codimension (K D V : Type*) [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    finrank K (residual K D V) = (finrank K V)^2 := by
  let e := LinearEquiv.ofBijective (readBlock K D V) ⟨injective K D V, surjective K D V⟩
  rw [e.finrank_eq, Module.finrank_linearMap,Module.finrank_linearMap,finrank_self,mul_one,pow_two]

theorem necessary [FiniteDimensional K V] {I : Type*} [Fintype I]
    (tests : residual K D V →ₗ[K] (I → K)) (h : Function.Injective tests) :
    finrank K V ^ 2 ≤ Fintype.card I := by
  have t := LinearMap.finrank_le_finrank_of_injective h
  rw [codimension,finrank_pi] at t
  exact t

/-- Any two spanning sets in the reduced coordinates give singleton
tests killing all the residual forms. In particular take two bases. -/
theorem sufficient {I J : Type*} (u : I → V) (v : J → V)
    (hu : Submodule.span K (Set.range u) = ⊤) (hv : Submodule.span K (Set.range v) = ⊤)
    (f : residual K D V)
    (h : ∀ i j, f.val (left K D V (u i)) (right K D V (v j)) = 0) : f = 0 := by
  let M := readBlock K D V f
  have m (i : I) : M (u i) = 0 := by
    have r : Submodule.span K (Set.range v) ≤ LinearMap.ker (M (u i)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact h i j
    rw [hv] at r
    exact LinearMap.ext fun x => r (Submodule.mem_top (x := x))
  have r : Submodule.span K (Set.range u) ≤ LinearMap.ker M := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact m i
  rw [hu] at r
  apply injective K D V
  rw [map_zero]
  exact LinearMap.ext fun x => r (Submodule.mem_top (x := x))

end
end Normals21
