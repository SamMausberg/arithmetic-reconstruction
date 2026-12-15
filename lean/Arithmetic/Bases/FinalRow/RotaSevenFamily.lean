import Arithmetic.Bases.FinalRow.RotaSevenTerminal
import Arithmetic.Bases.FinalRow.RotaSevenSlice

/-! No two resolutions on seven positions can produce opposite
three-frames on every coordinate triple. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}

abbrev Family (K : Type*) := Idx → Ray K

namespace Ray
variable (v w : Ray K) {i j k : Idx}
def xs (i j k : Idx) := ![v.x i,v.x j,v.x k]
def us (i j k : Idx) := ![v.u i,v.u j,v.u k]

lemma tri_eq : v.tri w i j k = v.us i j k ⬝ᵥ w.xs i j k := by
  simp [tri,prod,us,xs,dotProduct,Fin.sum_univ_succ,add_assoc]

lemma live_vectors (h : v.live i ∨ v.live j) :
    v.xs i j k ≠ 0 ∧ v.us i j k ≠ 0 := by
  rcases h with h|h
  · exact ⟨fun e => h.1 (congrFun e 0),fun e => h.2 (congrFun e 0)⟩
  exact ⟨fun e => h.1 (congrFun e 1),fun e => h.2 (congrFun e 1)⟩
end Ray

structure DualFamily (K : Type*) [Field K] where
  v : Family K
  covers : ∀ i, ∃ a, (v a).live i
  trace : ∀ a, (v a).total (v a) ≠ 0
  off : ∀ a b, a ≠ b → (v a).total (v b) = 0

def HasFrame (V : Family K) (A : Mat K) (i j k : Idx) :=
  ∀ a, (V a).live i ∨ (V a).live j → Member A ((V a).xs i j k) ((V a).us i j k)

namespace DualFamily
variable (X Y : DualFamily K) {i j k a b : Idx}

def Framed (i j k : Idx) : Prop := ∃ A : Mat K, A.det ≠ 0 ∧ HasFrame X.v A i j k
def Everywhere := ∀ i j k, i ≠ j → i ≠ k → j ≠ k → X.Framed i j k
def Opposed := ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
  ∃ A B : Mat K, A.det ≠ 0 ∧ B.det ≠ 0 ∧ Bad A B ∧ HasFrame X.v A i j k ∧ HasFrame Y.v B i j k

lemma Opposed.flip (h : X.Opposed Y) : Y.Opposed X := by
  intro i j k hij hik hjk
  obtain ⟨A,B,ha,hb,g,p,q⟩ := h i j k hij hik hjk
  exact ⟨B,A,hb,ha,g.swap,q,p⟩

lemma Opposed.all (h : X.Opposed Y) : X.Everywhere := by
  intro i j k hij hik hjk
  obtain ⟨A,_,ha,_,_,p,_⟩ := h i j k hij hik hjk
  exact ⟨A,ha,p⟩

lemma separate (h : X.Framed i j k) (ha : (X.v a).live i)
    (hb : (X.v b).live i ∨ (X.v b).live j) :
    ((X.v a).tri (X.v b) i j k = 0 ∧ (X.v b).tri (X.v a) i j k = 0) ∨
      ((X.v b).live i ∧ (X.v a).Same (X.v b) i j) := by
  obtain ⟨A,hA,h⟩ := h
  rw [Ray.tri_eq,Ray.tri_eq]
  rcases (h a (Or.inl ha)).rel (h b hb) hA with g|⟨c,d,hc,hd,hx,hu⟩
  · exact Or.inl g
  have x0 : (X.v b).x i = c * (X.v a).x i := congrFun hx 0
  have x1 : (X.v b).x j = c * (X.v a).x j := congrFun hx 1
  have u0 : (X.v b).u i = d * (X.v a).u i := congrFun hu 0
  have u1 : (X.v b).u j = d * (X.v a).u j := congrFun hu 1
  right
  constructor
  · exact ⟨x0.trans_ne (mul_ne_zero hc ha.1),u0.trans_ne (mul_ne_zero hd ha.2)⟩
  exact ⟨by rw [x0,x1]; ring,by rw [u0,u1]; ring⟩

def table (h : X.Everywhere) : Table K where
  vec := X.v
  covers := X.covers
  sep a b hn := by
    refine ⟨X.trace a,X.trace b,X.off a b hn,X.off b a hn.symm,?_⟩
    intro i j k hij hik hjk ha hb hdiff
    exact (X.separate (h _ _ _ hij hik hjk) ha (Or.inl hb)).resolve_right
      (fun he => hdiff he.2)

lemma orthogonal (h : X.Everywhere) : (X.table h).Orthogonal := by
  intro a b i j k hij hik hjk ha hb hn
  exact ((X.separate (h _ _ _ hij hik hjk) ha (Or.inr hb)).resolve_right
    (fun he => hn he.1)).1

lemma opposite (h : X.Opposed Y) {hx : X.Everywhere} {hy : Y.Everywhere} :
    (X.table hx).Cross (Y.table hy) := by
  intro a b i j k hij hik hjk ha hb
  obtain ⟨A,B,hA,hB,g,p,q⟩ := h i j k hij hik hjk
  rw [Ray.tri_eq]
  exact (p a (Or.inl ha)).mixed (q b (Or.inr hb)) hA hB g

theorem impossible (h : X.Opposed Y) : False := by
  have g := h.flip X Y
  exact Table.impossible _ _ (X.orthogonal (h.all X Y)) (Y.orthogonal (g.all Y X))
    (X.opposite Y h) (Y.opposite X g)

end DualFamily
end Rota.Seven
