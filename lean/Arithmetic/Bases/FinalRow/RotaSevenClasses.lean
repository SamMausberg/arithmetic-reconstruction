import Arithmetic.Bases.FinalRow.RotaSevenSupport

/-! Every diagonal class has size at most two. -/
noncomputable section
namespace Rota.Seven
open Matrix Set
open scoped Classical

variable {K : Type*} [Field K] {I : Type*}
namespace Ray
variable {v w z : Ray K} {i j k l : Idx}

lemma Collision.disagree (h : Collision v w i) (hj : v.live j) (hji : j ≠ i) : ¬v.agree w j := by
  obtain ⟨l,hd⟩ := h.diff
  by_cases e : j = l
  · rwa [e]
  exact (h.out hd e hji hj).elim

lemma Collision.no_three (h : Collision v w i) (p : Collision v z i) (q : Collision w z i) :
    False := by
  obtain ⟨j,hd⟩ := h.diff
  obtain ⟨hij,hv,hw⟩ := h.support hd
  have vj : v.live j := show j ∈ {a | v.live a} from by rw [hv]; simp
  have wj : w.live j := show j ∈ {a | w.live a} from by rw [hw]; simp
  have hp := p.disagree vj hij.symm
  have hq := q.disagree wj hij.symm
  have hp' : ¬z.agree v j := fun he => hp ⟨he.1.symm,he.2.symm⟩
  have hq' : ¬z.agree w j := fun he => hq ⟨he.1.symm,he.2.symm⟩
  have hz := p.cross hp
  have zn := mul_ne_zero_iff.mp (show v.u j * z.x j ≠ 0 from hz.trans_ne
    (neg_ne_zero.mpr one_ne_zero))
  have zu : z.u j ≠ 0 := left_ne_zero_of_mul (show z.u j * v.x j ≠ 0 from
    (p.symm.cross hp').trans_ne (neg_ne_zero.mpr one_ne_zero))
  exact hd ⟨mul_left_cancel₀ zu ((p.symm.cross hp').trans (q.symm.cross hq').symm),
    mul_right_cancel₀ zn.2 (hz.trans (q.cross hq).symm)⟩

lemma Separated.collision (h : Separated v w) (hv : v.live i) (hw : w.live i) :
    Collision (v.norm i) (w.norm i) i :=
  ⟨h.norm hv hw,v.norm_unit hv,w.norm_unit hw⟩

def support (v : Ray K) := {i | v.live i}

lemma norm_support (hv : v.live i) : (v.norm i).support = v.support :=
  Set.ext (fun _ => v.norm_live hv)

lemma Separated.shared (h : Separated v w) (hv : v.live i) (hw : w.live i) :
    v.support = w.support ∧ v.support.ncard = 2 := by
  have g := h.collision hv hw
  obtain ⟨j,hj⟩ := g.diff
  obtain ⟨hij,hv',hw'⟩ := g.support hj
  change (v.norm i).support = _ at hv'
  change (w.norm i).support = _ at hw'
  rw [norm_support hv] at hv'
  rw [norm_support hw] at hw'
  rw [hv',hw',ncard_pair hij]
  exact ⟨rfl,rfl⟩

end Ray

structure Table (K : Type*) [Field K] where
  vec : Idx → Ray K
  covers : ∀ i, ∃ a, (vec a).live i
  sep : ∀ a b, a ≠ b → (vec a).Separated (vec b)

namespace Table
variable (X : Table K) {a b c i j : Idx}

lemma label (a : Idx) : ∃ i, (X.vec a).live i := by
  obtain ⟨b,hb,_⟩ := Ray.spare a a a
  have ht := (X.sep a b hb.symm).self
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
  exact ⟨i,(X.vec a).live_iff.mpr hi⟩

lemma shared (ha : (X.vec a).live i) (hb : (X.vec b).live i) :
    (X.vec a).support = (X.vec b).support := by
  by_cases h : a = b
  · rw [h]
  exact ((X.sep a b h).shared ha hb).1

lemma third (hab : a ≠ b) (ha : (X.vec a).live i) (hb : (X.vec b).live i)
    (hc : (X.vec c).live i) : c = a ∨ c = b := by
  by_contra! hn
  exact ((X.sep a b hab).collision ha hb).no_three
    ((X.sep a c hn.1.symm).collision ha hc) ((X.sep b c hn.2.symm).collision hb hc)

def name (i : Idx) := (X.vec (X.covers i).choose).support

lemma name_eq (ha : (X.vec a).live i) : X.name i = (X.vec a).support :=
  X.shared (X.covers i).choose_spec ha

lemma belongs (i : Idx) : i ∈ X.name i := (X.covers i).choose_spec

lemma part_eq (a : Idx) : {i | X.name i = (X.vec a).support} = (X.vec a).support := by
  ext i
  exact ⟨fun hi => (show X.name i = _ from hi) ▸ X.belongs i,fun hi => X.name_eq hi⟩

end Table
end Rota.Seven
