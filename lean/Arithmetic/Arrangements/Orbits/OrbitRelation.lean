import Arithmetic.Arrangements.Orbits.OrbitClass

/-!
Calculus with a common summand. In the transitivity proof, the
intermediate module itself is added to the stabilizer.
-/
noncomputable section
namespace Orbit
variable {K : Type} [Field K]
section Linear
variable {U V W U' V' W' : Type}
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup U'] [Module K U'] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']

structure Short (s : U →ₗ[K] V) (j : V →ₗ[K] W) : Prop where
  inj : Function.Injective s
  onto : Function.Surjective j
  middle : ∀ v, j v = 0 ↔ ∃ u, s u = v

theorem Short.both {s : U →ₗ[K] V} {j : V →ₗ[K] W}
    {s' : U' →ₗ[K] V'} {j' : V' →ₗ[K] W'} (h : Short s j) (g : Short s' j') :
    Short (s.prodMap s') (j.prodMap j') where
  inj := h.inj.prodMap g.inj
  onto := h.onto.prodMap g.onto
  middle := by
    rintro ⟨a,b⟩
    simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero, h.middle,g.middle, Prod.exists,
      Prod.mk.injEq]
    aesop

end Linear

structure Extn (A M B : Rep K) where
  s : A.S →ₗ[K] M.S
  t : A.T →ₗ[K] M.T
  j : M.S →ₗ[K] B.S
  p : M.T →ₗ[K] B.T
  source : Short s j
  target : Short t p
  left : ∀ i x, t (A.arrow i x) = M.arrow i (s x)
  right : ∀ i x, p (M.arrow i x) = B.arrow i (j x)

namespace Extn
variable {A M B A' M' B' : Rep K}

def both (e : Extn A M B) (f : Extn A' M' B') : Extn (A.both A') (M.both M') (B.both B') where
  s := e.s.prodMap f.s
  t := e.t.prodMap f.t
  j := e.j.prodMap f.j
  p := e.p.prodMap f.p
  source := e.source.both f.source
  target := e.target.both f.target
  left i x := Prod.ext (e.left i x.1) (f.left i x.2)
  right i x := Prod.ext (e.right i x.1) (f.right i x.2)

def trivial (A : Rep K) : Extn (Rep.empty K) A A where
  s := 0
  t := 0
  j := LinearMap.id
  p := LinearMap.id
  source := ⟨fun _ _ _ => funext fun i => Fin.elim0 i,Function.surjective_id,fun _ =>
    ⟨fun h => ⟨0,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩⟩
  target := ⟨fun _ _ _ => funext fun i => Fin.elim0 i,Function.surjective_id,fun _ =>
    ⟨fun h => ⟨0,h.symm⟩,fun ⟨_,h⟩ => h.symm⟩⟩
  left i _ := (map_zero (A.arrow i)).symm
  right _ _ := rfl
end Extn

def Pre (a b : Cls K) : Prop :=
  ∃ (D M B : Rep K) (z : Cls K), Nonempty (Extn D M B) ∧
    cl M = cl D + (a + z) ∧ cl B = b + z

namespace Pre
variable {a b c a' b' : Cls K}

theorem refl (a : Cls K) : Pre a a := by
  obtain ⟨A,rfl⟩ := exists_rep a
  exact ⟨_,_,_,0,⟨Extn.trivial A⟩,by change cl A = 0 + (cl A + 0); simp,by simp⟩

theorem add (h : Pre a b) (k : Pre a' b') : Pre (a+a') (b+b') := by
  obtain ⟨D,M,B,z,⟨e⟩,hm,hb⟩ := h
  obtain ⟨D',M',B',z',⟨e'⟩,hm',hb'⟩ := k
  refine ⟨_,_,_,z+z',⟨e.both e'⟩,?_,?_⟩
  · rw [cl_both,cl_both,hm,hm']
    abel
  · rw [cl_both,hb,hb']
    abel

theorem trans (h : Pre a b) (k : Pre b c) : Pre a c := by
  obtain ⟨D,M,B,z,⟨e⟩,hm,hb⟩ := h
  obtain ⟨D',M',B',z',⟨e'⟩,hm',hb'⟩ := k
  refine ⟨_,_,_,z+z'+b,⟨e.both e'⟩,?_,?_⟩
  · rw [cl_both,cl_both,hm,hm']
    abel
  · rw [cl_both,hb,hb']
    abel

theorem cancel (h : Pre (a+c) (b+c)) : Pre a b := by
  obtain ⟨D,M,B,z,e,hm,hb⟩ := h
  exact ⟨D,M,B,c+z,e,by rw [hm,add_assoc a c z],by rw [hb,add_assoc]⟩

theorem split {A M B : Rep K} (e : Extn A M B) : Pre (cl M) (cl A + cl B) := by
  refine ⟨_,_,_,0,⟨e.both (Extn.trivial A)⟩,?_,?_⟩
  · rw [cl_both,cl_both,show cl (Rep.empty K) = 0 from rfl]
    abel
  · rw [cl_both]
    abel

theorem step {D M B : Rep K} (e : Extn D M B) (hm : cl M = cl D + a) :
    Pre a (cl B) :=
  ⟨D,M,B,0,⟨e⟩,by rw [hm,add_zero],by rw [add_zero]⟩

end Pre
end Orbit
