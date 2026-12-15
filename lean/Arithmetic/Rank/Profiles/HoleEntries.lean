import Arithmetic.Rank.Profiles.HolePivot

/-!
The independent entries of one copy. A scalar acts on E by scalar
multiplication. Each hole is an arbitrary endomorphism of E, with a
different slot for every occurrence. The first family of private rows
has a prescribed zero at its designated column. The unused value of
`off` at that index has no effect on the completed map.
-/
noncomputable section
namespace IndependentHoles
open Module LinearMap NCPoly

structure Pencil (K R C G : Type) where
  h : R → C → K
  c : R → C → G → K

structure Blanks (K R C G E : Type) [Field K] [AddCommGroup E] [Module K E] where
  z : R → C → End K E
  y : R → C → End K E
  x : G → End K E
  u : R → C → End K E
  off : R → C → C → End K E
  row : R → C → C → End K E

abbrev Columns (C E : Type) := (C → E) × E
abbrev Pivots (R C G E : Type) := E × (R → E) × (R → C → E) × (G → E)
abbrev PrivateRows (R C E : Type) := (R → C → E) × (R → C → E)

variable {K R C G E : Type} [Field K] [AddCommGroup E] [Module K E]
  [Fintype C] [Fintype G] [DecidableEq C]

def affine (L : Pencil K R C G) (x : G → End K E) (i : R) (j : C) : End K E :=
  L.h i j • LinearMap.id + ∑ g, L.c i j g • x g

def now (L : Pencil K R C G) (x : G → End K E) :
    (C → E) →ₗ[K] (R → E) := blockOp (affine L x)

def B (q : Blanks K R C G E) : Columns C E →ₗ[K] Pivots R C G E where
  toFun v := ((∑ j, v.1 j) + v.2,blockOp q.z v.1,
    (fun i j => q.y i j v.2),fun g => q.x g v.2)
  map_add' v w := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Finset.sum_add_distrib,
      map_add,Prod.mk_add_mk]
    exact Prod.ext (by dsimp; abel) rfl
  map_smul' a v := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,← Finset.smul_sum,
      map_smul,RingHom.id_apply,← smul_add]
    rfl

def A (L : Pencil K R C G) (q : Blanks K R C G E) :
    Pivots R C G E →ₗ[K] PrivateRows R C E where
  toFun p := ((fun i j => p.2.1 i + p.2.2.1 i j - q.u i j p.1),
    fun i j => p.2.2.1 i j - ∑ g, L.c i j g • p.2.2.2 g)
  map_add' p p' := by
    apply Prod.ext <;> funext i j <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,smul_add,
        Finset.sum_add_distrib] <;> abel
  map_smul' a p := by
    apply Prod.ext <;> funext i j <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,
        smul_add,smul_sub,Finset.smul_sum]
    simp only [smul_comm a]

def D (L : Pencil K R C G) (q : Blanks K R C G E) :
    Columns C E →ₗ[K] PrivateRows R C E where
  toFun v := ((fun i j => ∑ k, (if k = j then (0 : End K E) else q.off i j k) (v.1 k)),
    fun i j => (∑ k, q.row i j k (v.1 k)) + L.h i j • v.2)
  map_add' v w := by
    apply Prod.ext <;> funext i j <;>
      simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add,smul_add,
        Finset.sum_add_distrib]
    abel
  map_smul' a v := by
    apply Prod.ext <;> funext i j <;>
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply,
        smul_add,Finset.smul_sum]
    rw [smul_comm a]

def common : Pivots R C G E →ₗ[K] (R → E) :=
  -(LinearMap.fst K _ _).comp (LinearMap.snd K _ _)

def Z (q : Blanks K R C G E) : Columns C E →ₗ[K] (R → E) :=
  (blockOp q.z).comp (LinearMap.fst K _ _)

def S (L : Pencil K R C G) (q : Blanks K R C G E) :
    Columns C E →ₗ[K] PrivateRows R C E :=
  D L q - (A L q).comp (B q)

omit [Fintype G] [DecidableEq C] in
theorem common_neg (q : Blanks K R C G E) : common.comp (B q) = -Z q := rfl

theorem first (L : Pencil K R C G) (q : Blanks K R C G E) (v : Columns C E) (i : R) (j : C) :
    (S L q v).1 i j =
      (∑ k, (if k = j then (0 : End K E) else q.off i j k) (v.1 k)) -
      ((∑ k, q.z i k (v.1 k)) + q.y i j v.2 - q.u i j ((∑ k, v.1 k) + v.2)) := by
  rw [← blockOp_apply]
  rfl

theorem second (L : Pencil K R C G) (q : Blanks K R C G E) (v : Columns C E) (i : R) (j : C) :
    (S L q v).2 i j = (∑ k, q.row i j k (v.1 k)) +
      (affine L q.x i j - q.y i j) v.2 := by
  change ((∑ k, q.row i j k (v.1 k)) + L.h i j • v.2) -
    (q.y i j v.2 - ∑ g, L.c i j g • q.x g v.2) = _
  simp only [affine,sub_apply,add_apply,smul_apply,id_apply,LinearMap.sum_apply]
  abel

end IndependentHoles
