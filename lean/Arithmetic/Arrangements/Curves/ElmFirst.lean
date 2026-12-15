import Arithmetic.Arrangements.Curves.ElmThree

/-! The symmetric comparison through two opposite points. -/
noncomputable section
namespace Elm
open Module Orbit
variable {K : Type} [Field K] [Cubic K]

theorem push_bound {n j m : ℕ} {a b : R K} (ha : pole a ≤ n) (hb : pole b ≤ j)
    (h : n+j ≤ m) : pole (a*b) ≤ m := by
  rw [pole_mul]
  exact (add_le_add ha hb).trans (by exact_mod_cast h)

theorem pull_bound {n j m : ℕ} {a b : R K} (ha : pole a = n) (hb : pole (a*b) ≤ j)
    (h : j ≤ n+m) : pole b ≤ m := by
  rw [pole_mul,ha] at hb
  exact (WithBot.add_le_add_iff_left (x := (n : WithBot ℕ)) (by simp)).mp
    (hb.trans (by exact_mod_cast h))

def firstRules (p : Dot K) : Rules K where
  a := 1
  b := vert p.flip.y
  d := horiz p.x
  e := -vert p.flip.y
  f := horiz p.x
  g := 1
  ha := one_ne_zero
  hd := hne _
  hf := hne _
  hg := one_ne_zero
  orth := by ring

theorem opposite (p : Dot K) (hb : p.y ≠ 0) (d : ℕ) :
    Valid (firstRules p) (pointed p d) (plain K (d+2)) (plain K (d+2))
      (pointed p.flip (d+4)) := by
  constructor
  · intro x hx
    simp only [firstRules,one_mul,plain_iff]
    exact hx.1.trans (by exact_mod_cast (show d+1 ≤ d+2 by omega))
  · intro x hx
    obtain ⟨hw,he⟩ := (pointed_iff _ _ _).mp hx
    obtain ⟨y,hy⟩ := div_of_two p hb (r := vert p.flip.y*x)
      (by rw [map_mul,he,mul_zero])
      (by rw [map_mul,(vanishes _ _).mpr (belongs p.flip).2,zero_mul])
    refine ⟨y, (plain_iff _ _).mpr ?_,hy.symm⟩
    apply pull_bound (n := 2) (j := 3+(d+1)) (pole_horiz p.x) _ (by omega)
    rw [← hy]
    exact push_bound (n := 3) (pole_vert _).le hw le_rfl
  · intro u hu v hv
    let z := horiz p.x*v - vert p.flip.y*u
    refine ⟨z,(pointed_iff _ _ _).mpr ⟨?_,?_⟩,?_⟩
    · exact (pole_sub _ _).trans (max_le
        (push_bound (n := 2) (pole_horiz _).le ((plain_iff _ _).mp hv) (by omega))
        (push_bound (n := 3) (pole_vert _).le ((plain_iff _ _).mp hu) (by omega)))
    · simp only [z,horiz,vert,map_sub,map_mul,ev_x,ev_y,ev_c,flip_x,sub_self,zero_mul]
    · simp only [firstRules,z]; ring
  · intro u hu v hv he
    change -vert p.flip.y*u + horiz p.x*v = 0 at he
    have he' : vert p.flip.y*u = horiz p.x*v := by
      rw [neg_mul,neg_add_eq_zero] at he
      exact he
    have hz : ev p u = 0 := by
      have h := congrArg (ev p) he'
      rw [map_mul,map_mul,(vanishes _ _).mpr (belongs p).1,zero_mul,mul_eq_zero] at h
      exact h.resolve_left (by rw [vert,map_sub,ev_y,ev_c,flip_y,sub_neg_eq_add,←two_mul]; exact mul_ne_zero (not_two K) hb)
    refine ⟨u,(pointed_iff _ _ _).mpr ⟨?_,hz⟩,one_mul _⟩
    apply pull_bound (n := 3) (j := 2+(d+2)) (pole_vert p.flip.y) _ (by omega)
    rw [he']
    exact push_bound (n := 2) (pole_horiz _).le ((plain_iff _ _).mp hv) le_rfl

def first (p : Dot K) (hb : p.y ≠ 0) :
    Extn (N p 5) ((M K 7).both (M K 7)) (N p.flip 9) :=
  exactSequence (L:=twist p 5) (P:=free K 7) (Q:=free K 7) (H:=twist p.flip 9)
    (opposite p hb 5) (opposite p hb 8)
    (by change finrank K (plain K 7) + _ = finrank K (pointed p 5) + finrank K (pointed p.flip 9)
        simp only [free,dim_pointed]; rw [dim_plain _ (by decide)])
    (by simp only [twist,free,dim_pointed]; rw [dim_plain _ (by decide)])

end Elm
