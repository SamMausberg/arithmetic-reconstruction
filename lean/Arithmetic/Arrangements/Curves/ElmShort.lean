import Arithmetic.Arrangements.Curves.ElmOrder

/-! The shorter comparison has no gap in the intermediate degrees. -/
noncomputable section
namespace Elm.Shorter
open Orbit Module
variable {K : Type} [Field K] [Cubic K] [DecidableEq K] {p q t : Dot K}

abbrev A (t : Dot K) := (M K 4).both (N t 4)
abbrev B (K : Type) [Field K] [Cubic K] := (M K 2).both (M K 6)

def switch (r : Triple p q t) : Rules K where
  a := 1
  b := F p q
  d := horiz p.x
  e := -(horiz t.x * horiz q.x)
  f := G p q
  g := horiz t.x
  ha := one_ne_zero
  hd := hne _
  hf := right_ne_zero_of_mul (show F p q * G p q ≠ 0 by
    rw [factors r.pq r.sum]; exact mul_ne_zero (mul_ne_zero (hne _) (hne _)) (hne _))
  hg := hne _
  orth := by rw [mul_comm (G p q),factors r.pq r.sum]; ring

theorem steps (r : Triple p q t) (d : ℕ) :
    Valid (switch r) (pointed p d) (plain K (d+1)) (pointed t (d+1)) (pointed q (d+2)) := by
  constructor
  · intro x hx
    rw [switch,one_mul]
    exact hx.1
  · intro x hx
    obtain ⟨hw,he⟩ := (pointed_iff _ _ _).mp hx
    obtain ⟨y,hy⟩ := div_of_two p r.np (r:=F p q*x) (by rw [map_mul,he,mul_zero])
      (by rw [map_mul,through_p,zero_mul])
    refine ⟨y,(pointed_iff _ _ _).mpr ⟨?_,?_⟩,hy.symm⟩
    · apply pull_bound (n:=2) (j:=3+(d+1)) (pole_horiz p.x) _ (by omega)
      rw [←hy]
      exact push_bound (n:=3) (weight_F _ _) hw le_rfl
    · have h := congrArg (ev t) hy.symm
      rw [map_mul,map_mul,(through_t r.pq r.sum).1,zero_mul,mul_eq_zero] at h
      exact h.resolve_left (different p t r.pt)
  · intro u hu v hv
    obtain ⟨hw,ht⟩ := (pointed_iff _ _ _).mp hv
    obtain ⟨w,he⟩ := div_of_two t r.nt (r:=G p q*v) (by rw [map_mul,ht,mul_zero])
      (by rw [map_mul,(through_t r.pq r.sum).2,zero_mul])
    refine ⟨w - horiz q.x*u,(pointed_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · apply (pole_sub _ _).trans
      apply max_le
      · apply pull_bound (n:=2) (j:=3+(d+1+1)) (pole_horiz t.x) _ (by omega)
        rw [←he]
        exact push_bound (n:=3) (weight_G _ _) hw le_rfl
      · exact push_bound (n:=2) (pole_horiz _).le ((plain_iff _ _).mp hu) (by omega)
    · have h := congrArg (ev q) he.symm
      rw [map_mul,map_mul,through_q r.pq,zero_mul,mul_eq_zero] at h
      rw [map_sub,h.resolve_left (different t q r.qt.symm),map_mul,
        (vanishes _ _).mpr (belongs q).1,zero_mul,sub_zero]
    · change horiz t.x * _ = -(horiz t.x * horiz q.x) * u + G p q * v
      rw [he]; ring
  · intro u hu v _ he
    change -(horiz t.x * horiz q.x) * u + G p q * v = 0 at he
    have hp : ev p (G p q) = 0 := by
      rw [G,line,horiz,map_sub,map_add,map_mul,map_sub,ev_y,ev_x,ev_c,ev_c,ev_c]; ring
    have h := congrArg (ev p) he
    simp only [map_add,map_neg,map_mul,hp,map_zero,zero_mul,add_zero,mul_eq_zero] at h
    exact ⟨u,(pointed_iff _ _ _).mpr ⟨hu,h.resolve_left
      (neg_ne_zero.mpr (mul_ne_zero (different t p r.pt.symm) (different q p r.pq.symm)))⟩,one_mul _⟩

def first (r : Triple p q t) : Extn (N p 3) (A t) (N q 5) :=
  exactSequence (L:=twist p 3) (P:=free K 4) (Q:=twist t 4) (H:=twist q 5)
    (steps r 3) (steps r 6)
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide)])
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide)])

def vertical (p : Dot K) : Rules K where
  a := horiz p.x
  b := -horiz p.x
  d := 1
  e := 1
  f := 1
  g := 1
  ha := hne _
  hd := one_ne_zero
  hf := one_ne_zero
  hg := one_ne_zero
  orth := by ring

omit [DecidableEq K] in
theorem edges (p : Dot K) (hy : p.y ≠ 0) (d : ℕ) :
    Valid (vertical p) (plain K d) (pointed p (d+1)) (pointed p.flip (d+3)) (plain K (d+4)) := by
  constructor
  · intro x hx
    refine (pointed_iff _ _ _).mpr ⟨push_bound (n:=2) (pole_horiz p.x).le
      ((plain_iff _ _).mp hx) (by omega),?_⟩
    change ev p (horiz p.x * x) = 0
    rw [map_mul,(vanishes _ _).mpr (belongs p).1,zero_mul]
  · intro x hx
    refine ⟨-(horiz p.x*x),(pointed_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · have hh : pole (horiz p.x*x) ≤ ↑(d+3+1) := push_bound (n:=2) (pole_horiz p.x).le
        ((plain_iff _ _).mp hx) (by omega)
      simpa using (pole_smul (-1:K) _).trans hh
    · rw [map_neg,map_mul,←flip_x p,(vanishes _ _).mpr (belongs p.flip).1,zero_mul,neg_zero]
    · simp only [vertical,one_mul,neg_mul]
  · intro u hu v hv
    refine ⟨u+v,(plain_iff _ _).mpr ((pole_add _ _).trans (max_le ?_ hv.1)),by
      simp only [vertical,one_mul]⟩
    exact ((pointed_iff _ _ _).mp hu).1.trans (by exact_mod_cast (show d+1+1 ≤ d+4 by omega))
  · intro u hu v hv he
    change 1 * u + 1 * v = 0 at he
    rw [one_mul,one_mul] at he
    have hz : ev p.flip u = 0 := by rw [eq_neg_of_add_eq_zero_left he,map_neg,
      ((pointed_iff _ _ _).mp hv).2,neg_zero]
    obtain ⟨x,hx⟩ := div_of_two p hy ((pointed_iff _ _ _).mp hu).2 hz
    refine ⟨x,(plain_iff _ _).mpr ?_,hx.symm⟩
    apply pull_bound (n:=2) (j:=d+1+1) (pole_horiz p.x) _ (by omega)
    rw [←hx]
    exact hu.1

def second (p : Dot K) (hy : p.y ≠ 0) : Extn (M K 2) ((N p 3).both (N p.flip 5)) (M K 6) :=
  exactSequence (L:=free K 2) (P:=twist p 3) (Q:=twist p.flip 5) (H:=free K 6)
    (edges p hy 2) (edges p hy 5)
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide),dim_plain _ (by decide)])
    (by simp only [free,twist,dim_pointed]; rw [dim_plain _ (by decide),dim_plain _ (by decide)])

end Elm.Shorter
