import Arithmetic.Bases.Triangles.RotaTriangleReference
import Mathlib.Tactic.FinCases

/-!
# The six moving lines of a local Latin trade

We use cyclic coordinates. The four prescribed reference cells have
row-column pairs RC, RB, UC, VB. The other six cells move with Q, one
along each of the six fixed coordinate lines C, B, S, a, U, V.
-/
noncomputable section
namespace Rota.Triangle.Trade
open Set
open scoped Classical

variable {G : Type*}

structure Site (G : Type*) where
  i : Fin 3
  r : G
  c : G
  s : G

def site {τ : Type*} (T : τ → Tri G) (κ : τ → Fin 3) (t : τ) : Site G :=
  ⟨κ t,T t (κ t),T t (κ t+1),T t (κ t+2)⟩

namespace Site
variable (w : Site G)

def target : Tri G := triple w.i w.r w.c w.s

@[simp] lemma site_target {τ : Type*} (T : τ → Tri G) (κ : τ → Fin 3) (t : τ) :
    (site T κ t).target = T t := by
  apply tri_ext (κ t) <;> simp only [target,site,triple_fst,triple_snd,triple_third]

variable [Group G]

def a := third w.r w.c
def b := third w.s w.r
def u := third w.c w.s
def v := third w.b w.a
def d (q : G) := third w.s q
def e (q : G) := third w.a q
def g (q : G) := third q w.c
def h (q : G) := third q w.b

def root : Set (Tri G) := roots w.i w.r w.c w.s

def fixed : Fin 6 → Fin 3
  | 0 | 1 => w.i+1
  | 2 | 3 => w.i+2
  | 4 | 5 => w.i

def helper (q : G) : Fin 6 → Tri G
  | 0 => ref w.i q w.c
  | 1 => ref w.i q w.b
  | 2 => ref (w.i+2) w.s q
  | 3 => ref (w.i+2) w.a q
  | 4 => ref w.i w.u (w.d q)
  | 5 => ref w.i w.v (w.e q)

def support (q : G) := w.root ∪ Set.range (w.helper q)

lemma support_sub (q : G) : w.support q ⊆ reference := by
  rintro p (hp | ⟨l,rfl⟩)
  · rcases hp with rfl | rfl | rfl | rfl <;> exact ref_mem .. 
  fin_cases l <;> exact ref_mem ..

lemma third_inj_left (y : G) : Function.Injective (fun x : G => third x y) := by
  intro x z h
  simpa only [third_left] using congrArg (third y) h

lemma third_inj_right (x : G) : Function.Injective (third x) := by
  intro y z h
  simpa only [third_right] using congrArg (fun a => third a x) h

lemma intercalate {u q c s : G} (h : (q⁻¹ * u) * (q⁻¹ * u) = 1)
    (hu : third u c = s) : third u (third s q) = third q c := by
  subst s
  have hd : third (third u c) q = (q⁻¹ * u) * c := by simp [third,mul_assoc]
  have hd' : (q⁻¹ * u) * third (third u c) q = c := by
    rw [hd,← mul_assoc,h,one_mul]
  have he := congrArg (fun t => q * t) hd'
  simp only [← mul_assoc,mul_inv_cancel,one_mul] at he
  exact congrArg Inv.inv he

structure Good (w : Site G) (q : G) : Prop where
  off : w.s ≠ w.a
  qr : q ≠ w.r
  qu : q ≠ w.u
  qv : q ≠ w.v
  ud : third w.u (w.d q) = w.g q
  ve : third w.v (w.e q) = w.h q

lemma good {χ : G → Bool} (sign : Signed χ) {q : G} (hoff : w.s ≠ w.a)
    (hqr : q ≠ w.r) (hu : χ q ≠ χ w.u) : w.Good q := by
  have eq : χ w.v = χ w.u := by
    simp only [v,b,a,u,sign.third_sign]
    cases χ w.r <;> cases χ w.c <;> cases χ w.s <;> rfl
  have hv : χ q ≠ χ w.v := eq ▸ hu
  exact ⟨hoff,hqr,fun e => hu (congrArg χ e),fun e => hv (congrArg χ e),
    intercalate (sign.invol _ _ hu.symm) (third_right w.c w.s),
    intercalate (sign.invol _ _ hv.symm) (third_right w.b w.a)⟩

namespace Good
variable {w} {q : G} (H : w.Good q)
include H

lemma bc : w.b ≠ w.c := by
  intro e
  apply H.off
  exact (third_left w.s w.r).symm.trans (congrArg (third w.r) e)

lemma ur : w.u ≠ w.r := by
  intro e
  apply H.off
  exact (third_right w.c w.s).symm.trans (congrArg (fun t => third t w.c) e)

lemma vr : w.v ≠ w.r := by
  intro e
  apply H.off
  exact (third_left w.s w.r).symm.trans
    ((congrArg (fun t => third t w.b) e.symm).trans (third_right w.b w.a))

lemma dc : w.d q ≠ w.c := by
  intro e
  exact H.qu ((third_right w.s q).symm.trans (congrArg (fun t => third t w.s) e))

lemma db : w.d q ≠ w.b := fun e => H.qr (third_inj_right w.s e)

lemma ec : w.e q ≠ w.c := by
  intro e
  exact H.qr (third_inj_right w.a (e.trans (third_right w.r w.c).symm))

lemma eb : w.e q ≠ w.b := by
  intro e
  exact H.qv ((third_right w.a q).symm.trans (congrArg (fun t => third t w.a) e))

lemma de : w.d q ≠ w.e q := fun e => H.off (third_inj_left q e)

end Good
end Site
end Rota.Triangle.Trade
