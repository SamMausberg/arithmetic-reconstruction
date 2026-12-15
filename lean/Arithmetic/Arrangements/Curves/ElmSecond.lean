import Arithmetic.Arrangements.Curves.ElmFirst
import Arithmetic.Arrangements.Curves.ElmChord

/-! The second exact sequence switches from p and q to p+q. -/
noncomputable section
namespace Elm
open Orbit Module
variable {K : Type} [Field K] [Cubic K] [DecidableEq K] {p q t : Dot K}

structure Triple (p q t : Dot K) : Prop where
  np : p.y ≠ 0
  nq : q.y ≠ 0
  nt : t.y ≠ 0
  pq : p.x ≠ q.x
  pt : p.x ≠ t.x
  qt : q.x ≠ t.x
  sum : p.pt + q.pt = t.pt

variable (r : Triple p q t)

def Triple.rules (r : Triple p q t) : Rules K where
  a := horiz p.x
  b := -G p q
  d := horiz t.x
  e := horiz q.x
  f := F p q
  g := horiz q.x
  ha := hne _
  hd := hne _
  hf := left_ne_zero_of_mul (show F p q * G p q ≠ 0 by
    rw [factors r.pq r.sum]; exact mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))
  hg := hne _
  orth := by rw [mul_neg,factors r.pq r.sum]; ring

omit [DecidableEq K] in
theorem different (a b : Dot K) (hab : a.x ≠ b.x) : ev b (horiz a.x) ≠ 0 := by
  rw [horiz,map_sub,ev_x,ev_c]
  exact sub_ne_zero.mpr hab.symm

theorem joining (d : ℕ) :
    Valid r.rules (pointed t d) (pointed p (d+2)) (pointed q (d+6))
      (plain K (d+8)) := by
  constructor
  · intro x hx
    change horiz p.x*x ∈ _
    refine (pointed_iff _ _ _).mpr ⟨?_,?_⟩
    · exact push_bound (n:=2) (pole_horiz _).le ((pointed_iff _ _ _).mp hx).1 (by omega)
    · rw [map_mul,(vanishes _ _).mpr (belongs p).1,zero_mul]
  · intro x hx
    obtain ⟨hw,he⟩ := (pointed_iff _ _ _).mp hx
    obtain ⟨y,hy⟩ := div_of_two t r.nt (r := G p q*x)
      (by rw [map_mul,he,mul_zero])
      (by rw [map_mul,(through_t r.pq r.sum).2,zero_mul])
    refine ⟨-y,(pointed_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · have hyw : pole y ≤ ↑(d+6+1) := by
        apply pull_bound (n := 2) (j := 3+(d+1)) (pole_horiz t.x) _ (by omega)
        rw [←hy]
        exact push_bound (n:=3) (weight_G _ _) hw le_rfl
      simpa using (pole_smul (-1:K) y).trans hyw
    · have h := congrArg (ev q) hy.symm
      rw [map_mul,map_mul,through_q r.pq,zero_mul,mul_eq_zero] at h
      rw [map_neg,h.resolve_left (different t q r.qt.symm),neg_zero]
    · change horiz t.x * -y = -G p q * x
      rw [mul_neg,neg_mul,hy]
  · intro u hu v hv
    obtain ⟨hw,hq⟩ := (pointed_iff _ _ _).mp hv
    obtain ⟨w,hw'⟩ := div_of_two q r.nq (r := F p q*v)
      (by rw [map_mul,hq,mul_zero])
      (by rw [map_mul,through_neg_q r.pq,zero_mul])
    refine ⟨u+w,(plain_iff _ _).mpr ((pole_add _ _).trans (max_le ?_ ?_)),?_⟩
    · exact ((pointed_iff _ _ _).mp hu).1.trans (by exact_mod_cast (show d+2+1 ≤ d+8 by omega))
    · apply pull_bound (n := 2) (j := 3+(d+6+1)) (pole_horiz q.x) _ (by omega)
      rw [← hw']
      exact push_bound (n:=3) (weight_F _ _) hw le_rfl
    · change horiz q.x*(u+w) = horiz q.x*u + F p q*v
      rw [mul_add,hw']
  · intro u hu v _ he
    change horiz q.x*u + F p q*v = 0 at he
    have key (a : Dot K) (hqa : q.x ≠ a.x) (hf : ev a (F p q) = 0) : ev a u = 0 := by
      have h := congrArg (ev a) he
      rw [map_add,map_mul,map_mul,hf,zero_mul,add_zero,map_zero,mul_eq_zero] at h
      exact h.resolve_left (different q a hqa)
    obtain ⟨hw,hp⟩ := (pointed_iff _ _ _).mp hu
    obtain ⟨x,hx⟩ := div_of_two p r.np hp (key p.flip r.pq.symm (through_p p q))
    refine ⟨x,(pointed_iff _ _ _).mpr ⟨?_,?_⟩,hx.symm⟩
    · apply pull_bound (n:=2) (j:=d+2+1) (pole_horiz p.x) _ (by omega)
      rwa [←hx]
    · have h := key t r.qt (through_t r.pq r.sum).1
      rw [hx,map_mul,mul_eq_zero] at h
      exact h.resolve_left (different p t r.pt)

def second (r : Triple p q t) : Extn (N t 3) ((N p 5).both (N q 9)) (M K 11) :=
  exactSequence (L:=twist t 3) (P:=twist p 5) (Q:=twist q 9) (H:=free K 11)
    (joining r 3) (joining r 6)
    (by simp only [twist,free,dim_pointed]; rw [dim_plain _ (by decide)])
    (by simp only [twist,free,dim_pointed]; rw [dim_plain _ (by decide)])

end Elm
