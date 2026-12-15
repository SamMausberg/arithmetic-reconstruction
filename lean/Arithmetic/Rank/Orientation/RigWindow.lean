import Arithmetic.Rank.Orientation.RigReal
import Arithmetic.Rank.Bounds.RankCorrection

/-!
A triple of coordinate anchors has a common exterior projection. Every
complete context in its frame has the same rank and is annihilated by that
projection. The rank discrepancy of two context sums is at most twice the
global excess d. No invariant subspace of spare coordinates is assumed.
-/

namespace RankGap.Transfer

open Module Graph922 Label Vertex

variable {K V W I : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {d : ℕ}

def baseSum (F : RawFrame K V W) :=
  (F.v (p 0)).P + (F.v (p 1)).P + (F.v (p 2)).P

structure Window (K V W : Type*) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (d : ℕ) extends RawFrame K V W where
  H : End K W
  HH : H*H = H
  gap : rk (1-H) ≤ d
  outside : ∀ l, (H-baseSum toRawFrame)*(v l).P = 0 ∧
    (v l).P*(H-baseSum toRawFrame) = 0

theorem triple_id_rank [FiniteDimensional K W] {a b c : Vertex K V W}
    (h : a.triple b c) :
    (a.P+b.P+c.P)*(a.P+b.P+c.P) = a.P+b.P+c.P ∧
    rk (a.P+b.P+c.P) = 3 * finrank K V := by
  obtain ⟨⟨ab,ba⟩,⟨ac,ca⟩,bc,cb⟩ := h
  have sumid : (a.P+b.P)*(a.P+b.P) = a.P+b.P := by
    simp only [add_mul,mul_add,P_zero ab,P_zero ba,P_id,add_zero,zero_add]
  have sub : (a.P+b.P)*c.P = 0 := by rw [add_mul,P_zero ac,P_zero bc,zero_add]
  have sub' : c.P*(a.P+b.P) = 0 := by rw [mul_add,P_zero ca,P_zero cb,zero_add]
  constructor
  · rw [add_mul,mul_add (a.P+b.P) (a.P+b.P) c.P,mul_add c.P (a.P+b.P) c.P,sumid,sub,sub',P_id,zero_add,add_zero]
  · rw [rk_orth_add sumid (P_id _) sub sub', rk_orth_add (P_id _) (P_id _) (P_zero ab) (P_zero ba),
        rk_vertex,rk_vertex,rk_vertex]
    omega

namespace Window

variable (F : Window K V W d)

def a (i : Axis) := F.v (p i)
def P (i : Axis) := (F.a i).P
def D (i j : Axis) := (F.v (r i j)).P - F.P i
def S := baseSum F.toRawFrame
def E := F.H - F.S

theorem P_id (i : Axis) : F.P i * F.P i = F.P i := Vertex.P_id _
theorem P_zero {i j : Axis} (ne : i ≠ j) : F.P i * F.P j = 0 :=
  Vertex.P_zero (F.pp i j ne)

theorem base_triple : (F.a 0).triple (F.a 1) (F.a 2) :=
  ⟨⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩,
    ⟨F.pp _ _ (by decide),F.pp _ _ (by decide)⟩, F.pp _ _ (by decide),F.pp _ _ (by decide)⟩

theorem permute (i j k : Axis) (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) :
    F.P i + F.P j + F.P k = F.S := by
  have all : ∀ i j k : Axis, i ≠ j → j ≠ k → i ≠ k →
      (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
      (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
      (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0) := by decide
  change F.P i + F.P j + F.P k = F.P 0 + F.P 1 + F.P 2
  rcases all i j k ij jk ik with
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    <;> abel

theorem ext_orth (i j k : Label) :
    (F.v i).P * F.E + (F.v j).P * F.E + (F.v k).P * F.E = 0 ∧
    F.E * (F.v i).P + F.E * (F.v j).P + F.E * (F.v k).P = 0 := by
  simp only [E,S,(F.outside _).1,(F.outside _).2,zero_add,and_self]

theorem ext_sum (i j k : Label) :
    ((F.v i).P + (F.v j).P + (F.v k).P)*F.E = 0 ∧
    F.E*((F.v i).P + (F.v j).P + (F.v k).P) = 0 := by
  simp only [add_mul,mul_add]
  exact F.ext_orth _ _ _

variable [FiniteDimensional K W]

theorem ext_id : F.E * F.E = F.E := by
  have orth : F.S*F.E=0 ∧ F.E*F.S=0 := F.ext_sum (p 0) (p 1) (p 2)
  have ss : F.S*F.S = F.S := (triple_id_rank F.base_triple).1
  have eq : F.H = F.S + F.E := by unfold E; abel
  have h := F.HH
  rw [eq,add_mul,mul_add,mul_add,ss,orth.1,orth.2,zero_add,add_zero] at h
  exact add_left_cancel h

theorem context {i j k : Label} (h : (F.v i).triple (F.v j) (F.v k)) :
    Near ((F.v i).P + (F.v j).P + (F.v k).P) F.S (2*d) := by
  let B := (F.v i).P + (F.v j).P + (F.v k).P
  have ⟨bb,br⟩ := triple_id_rank h
  have ⟨ss,sr⟩ := triple_id_rank F.base_triple
  change F.S*F.S = F.S at ss
  change rk F.S = 3 * finrank K V at sr
  have bo : B*F.E=0 ∧ F.E*B=0 := F.ext_sum i j k
  have so : F.S*F.E=0 ∧ F.E*F.S=0 := F.ext_sum (p 0) (p 1) (p 2)
  have heq : F.S + F.E = F.H := by unfold E; abel
  have id : (B+F.E)*(B+F.E) = B+F.E := by
    rw [add_mul,mul_add B B F.E,mul_add F.E B F.E,bo.1,bo.2,F.ext_id,zero_add,add_zero]
    exact congrArg (· + F.E) bb
  have equal : rk (B+F.E) = rk F.H := by
    rw [rk_orth_add bb F.ext_id bo.1 bo.2, ← heq, rk_orth_add ss F.ext_id so.1 so.2,br,sr]
  have gap : rk (1-(B+F.E)) ≤ d := by
    have s := rk_complement F.HH
    have b := rk_complement id
    rw [equal] at b
    have d0 := F.gap
    omega
  change rk (B-F.S) ≤ _
  rw [show B-F.S = (1-F.H)-(1-(B+F.E)) by unfold E; abel]
  exact (rk_sub _ _).trans ((Nat.add_le_add F.gap gap).trans_eq (two_mul d).symm)

end Window

namespace SlotFit

variable (F : SlotFit I K V W)

theorem ban {x y : RigNode I} (b : RigBan x y) : (F.v x).apart (F.v y) :=
  ⟨F.fit _ _ (Rig.ban_distinct b) (fun h => h.2.1 b),
   F.fit _ _ (Ne.symm (Rig.ban_distinct b)) (fun h => h.2.2 b)⟩

def rawAt (i j : I) (ne : i ≠ j) : RawFrame K V W :=
  Graph922.raw (fun l => F.v (rigSlot i j l))
    (fun a b h => (F.ban (.inside i j ne a b h)).1)

variable [Fintype I]

def packed := pack F.anchor F.off

theorem sum_axis : F.packed.P = ∑ i, (F.anchor i).P := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.sum_apply]
  exact combine_apply F.anchor (collect F.anchor x)

theorem total_gap [FiniteDimensional K V] [FiniteDimensional K W]
    (hd : finrank K W = Fintype.card (Option I) * finrank K V + d) :
    rk (1-F.packed.P) = d := by
  have bound := rk_complement (Vertex.P_id F.packed)
  rw [rk_vertex,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,hd] at bound
  exact Nat.add_left_cancel bound

omit F in
theorem sum_three {M : Type*} [AddCommMonoid M] (i j : I) (ij : i ≠ j)
    (f : Option I → M) (off : ∀ k, i ≠ k → j ≠ k → f (some k) = 0) :
    ∑ k, f k = f (some i) + f (some j) + f none := by
  classical
  have decomp : (∑ k, f k) = ∑ k,
      ((if k = some i then f (some i) else 0) + (if k = some j then f (some j) else 0) +
       (if k = none then f none else 0)) := by
    apply Finset.sum_congr rfl
    rintro (_|k) _
    · simp
    · by_cases ik : i = k
      · subst k; simp [ij]
      by_cases jk : j = k
      · subst k; simp [Ne.symm ij]
      simp [Ne.symm ik,Ne.symm jk,off k ik jk]
  rw [decomp]
  simp [Finset.sum_add_distrib]

def window [FiniteDimensional K V] [FiniteDimensional K W]
    (hd : finrank K W = Fintype.card (Option I) * finrank K V + d)
    (i j : I) (ne : i ≠ j) : Window K V W d where
  toRawFrame := F.rawAt i j ne
  H := F.packed.P
  HH := Vertex.P_id _
  gap := (F.total_gap hd).le
  outside := by
    intro l
    let X := (F.rawAt i j ne).v l
    have ext (k : I) (ik : i ≠ k) (jk : j ≠ k) : X.apart (F.anchor (some k)) :=
      F.ban (.outside i j k ne ik jk (slot l))
    change (F.packed.P - ((F.anchor (some i)).P + (F.anchor (some j)).P +
      (F.anchor none).P)) * X.P = 0 ∧
      X.P * (F.packed.P - ((F.anchor (some i)).P + (F.anchor (some j)).P +
      (F.anchor none).P)) = 0
    rw [F.sum_axis,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,
      sum_three i j ne (fun k => (F.anchor k).P * X.P)
        (fun k ik jk => Vertex.P_zero (ext k ik jk).2),
      sum_three i j ne (fun k => X.P * (F.anchor k).P)
        (fun k ik jk => Vertex.P_zero (ext k ik jk).1)]
    simp only [add_mul,mul_add,sub_self,and_self]

end SlotFit
end RankGap.Transfer
