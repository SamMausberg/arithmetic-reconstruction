import Arithmetic.Rank.Profiles.Fibonacci

/-!
A recursive finite-dimensional model of the Fibonacci equations.
The spaces X,Y grow to ((X × Y) × K),X. A single omitted coordinate
moves to the new scalar summand at each step.
-/

namespace FibonacciRank

open LinearMap Module

structure Model (K X Y : Type*) [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] where
  tx : X →ₗ[K] X
  ty : Y →ₗ[K] Y
  u : (X × Y) →ₗ[K] X
  v : X →ₗ[K] Y
  p : X
  z : X →ₗ[K] K
  a : (X × Y) →ₗ[K] X
  b : X →ₗ[K] (X × Y)
  c : X →ₗ[K] Y
  d : Y →ₗ[K] X
  s : X →ₗ[K] (X × Y)
  t : Y →ₗ[K] X
  zp : z p = 1
  ztx : ∀ x, z (tx x) = 0
  zu : ∀ w, z (u w) = 0
  ap : a (p,0) = 0
  bp : b p = 0
  up : u (p,0) = tx p
  ut : ∀ w, u ((tx.prodMap ty) w) = tx (u w)
  vt : ∀ x, v (tx x) = ty (v x)
  ua : ∀ w, a ((tx.prodMap ty) w) = u w
  ub : ∀ w, b (u w) = (tx.prodMap ty) w
  vc : ∀ x, c (tx x) = v x
  vd : ∀ x, d (v x) = tx x
  us : ∀ x, u (s x) = x - z x • p
  vs : ∀ y, v (t y) = y

namespace Model
variable {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y]
  [Module K Y]

def seed (K : Type*) [Field K] : Model K K (Fin 0 → K) where
  tx := 0
  ty := 0
  u := 0
  v := 0
  p := 1
  z := LinearMap.id
  a := 0
  b := 0
  c := 0
  d := 0
  s := 0
  t := 0
  zp := rfl
  ztx := by simp
  zu := by simp
  ap := rfl
  bp := rfl
  up := rfl
  ut := by simp
  vt := by simp
  ua := by simp
  ub := by intro w; exact Prod.ext rfl rfl
  vc := by simp
  vd := by simp
  us := by simp
  vs := by intro y; exact Subsingleton.elim _ _

def extend (f : X →ₗ[K] Y) (q : Y) : X × K →ₗ[K] Y :=
  f.coprod ((LinearMap.id : K →ₗ[K] K).smulRight q)

@[simp] lemma extend_apply (f : X →ₗ[K] Y) (q : Y) (x : X) (u : K) :
    extend f q (x,u) = f x + u • q := rfl

variable (m : Model K X Y)

def newTx : (X × Y) × K →ₗ[K] (X × Y) × K :=
  (extend (m.tx.prodMap m.ty) (m.p,0)).prod 0

def newV : (X × Y) × K →ₗ[K] X := extend m.u m.p

def newU : ((X × Y) × K) × X →ₗ[K] (X × Y) × K :=
  (m.newV.prodMap m.v).prod 0

def newC : (X × Y) × K →ₗ[K] X :=
  (m.a + (m.z.comp (fst K X Y)).smulRight m.p).comp (fst K (X × Y) K)

def newA : ((X × Y) × K) × X →ₗ[K] (X × Y) × K :=
  (m.newC.prodMap m.c).prod 0

def newD : X →ₗ[K] (X × Y) × K :=
  (m.b + m.z.smulRight (m.p,0)).prod 0

def newB : (X × Y) × K →ₗ[K] ((X × Y) × K) × X :=
  (m.newD.prodMap m.d).comp (fst K (X × Y) K)

def newT : X →ₗ[K] (X × Y) × K := m.s.prod m.z

def newS : (X × Y) × K →ₗ[K] ((X × Y) × K) × X :=
  (m.newT.prodMap m.t).comp (fst K (X × Y) K)

@[simp] lemma tx_eval (w : X × Y) (u : K) :
    m.newTx (w,u) = ((m.tx.prodMap m.ty) w + u • (m.p,0),0) := rfl

@[simp] lemma v_eval (w : X × Y) (u : K) :
    m.newV (w,u) = m.u w + u • m.p := rfl

@[simp] lemma u_eval (w : (X × Y) × K) (x : X) :
    m.newU (w,x) = ((m.newV w, m.v x),0) := rfl

@[simp] lemma c_eval (w : X × Y) (u : K) :
    m.newC (w,u) = m.a w + m.z w.1 • m.p := rfl

@[simp] lemma a_eval (w : (X × Y) × K) (x : X) :
    m.newA (w,x) = ((m.newC w,m.c x),0) := rfl

@[simp] lemma d_eval (x : X) :
    m.newD x = (m.b x + m.z x • (m.p,0),0) := rfl

@[simp] lemma b_eval (w : X × Y) (u : K) :
    m.newB (w,u) = (m.newD w.1,m.d w.2) := rfl

@[simp] lemma t_eval (x : X) : m.newT x = (m.s x,m.z x) := rfl

@[simp] lemma s_eval (w : X × Y) (u : K) :
    m.newS (w,u) = (m.newT w.1,m.t w.2) := rfl

lemma us_eq (x : X) : m.u (m.s x) + m.z x • m.p = x := by
  rw [m.us,sub_add_cancel]

lemma z_txp (w : X × Y) (u : K) :
    m.z (((m.tx.prodMap m.ty) w + u • (m.p,0)).1) = u := by
  simp [m.ztx,m.zp]

lemma new_vt (w : (X × Y) × K) : m.newV (m.newTx w) = m.tx (m.newV w) := by
  obtain ⟨w,u⟩ := w
  simp only [tx_eval, v_eval,map_add,map_smul,m.ut,m.up,zero_smul,add_zero]

lemma new_vc (w : (X × Y) × K) : m.newC (m.newTx w) = m.newV w := by
  obtain ⟨w,u⟩ := w
  simp only [tx_eval,c_eval,v_eval,map_add,map_smul,m.ua,m.ap,smul_zero,add_zero,m.z_txp]

lemma new_vd (w : (X × Y) × K) : m.newD (m.newV w) = m.newTx w := by
  obtain ⟨w,u⟩ := w
  rw [v_eval,d_eval,tx_eval]
  simp [m.ub,m.bp,m.zu,m.zp,Prod.smul_mk]

lemma new_vs (x : X) : m.newV (m.newT x) = x := by
  rw [t_eval,v_eval,us_eq]

def grow : Model K ((X × Y) × K) X where
  tx := m.newTx
  ty := m.tx
  u := m.newU
  v := m.newV
  p := (0,1)
  z := snd K (X × Y) K
  a := m.newA
  b := m.newB
  c := m.newC
  d := m.newD
  s := m.newS
  t := m.newT
  zp := rfl
  ztx := by intro x; rfl
  zu := by intro w; rfl
  ap := by simp
  bp := by simp
  up := by simp
  ut := by
    rintro ⟨w,x⟩
    rw [prodMap_apply]
    change m.newU (m.newTx w,m.tx x) = m.newTx (m.newU (w,x))
    rw [u_eval, u_eval, m.new_vt, tx_eval,zero_smul,add_zero,m.vt]
    rfl
  vt := m.new_vt
  ua := by
    rintro ⟨w,x⟩
    change m.newA (m.newTx w,m.tx x) = m.newU (w,x)
    rw [a_eval,u_eval,m.new_vc,m.vc]
  ub := by
    rintro ⟨w,x⟩
    rw [u_eval, b_eval]
    change (m.newD (m.newV w),m.d (m.v x)) = (m.newTx w,m.tx x)
    rw [m.new_vd,m.vd]
  vc := m.new_vc
  vd := m.new_vd
  us := by
    rintro ⟨⟨x,y⟩,u⟩
    rw [s_eval, u_eval]
    change ((m.newV (m.newT x),m.v (m.t y)),(0:K)) = _
    rw [m.new_vs,m.vs]
    simp [Prod.smul_mk]
  vs := m.new_vs

end Model
end FibonacciRank
