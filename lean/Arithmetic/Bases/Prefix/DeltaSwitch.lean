import Arithmetic.Bases.Prefix.DeltaSmallBlocks

/-! A triangle whose labels all avoid the coordinate sides may be repaired
    using an adjacent projected pair. A failed switch forces parallelism
    in the three-dimensional projection. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B X P Q D : Set α}
  {a b c x y z u : α}

lemma Rank.live_replace (hP : R.Base P) (hx : x ∈ R.live) :
    ∃ u ∈ P, R.Base (insert x (P \ {u})) := by
  have he := R.res_rank hP {x}
  have hh := (R.res {x} P).live_rank
  rw [he,show R {x} = 1 from hx] at hh
  obtain ⟨u,hu⟩ := (ncard_pos).mp
    (show 0 < (R.res {x} P).live.ncard from hh.ge.trans ((R.res {x} P).cap _))
  have hp := R.res_live_subset _ _ hu
  have h := (hits_res hP hp).mpr hu
  have hg := R.grow h
  have hr := hP.omit hp
  have hc := ncard_insert_le x (P \ {u})
  rw [ncard_diff_singleton_add_one hp,R.base_ncard hP] at hc
  exact ⟨u,hp,R.base_of_span (hg.trans hr) hc⟩

omit [Finite α] in
lemma Rank.support_side (h : R.Tri a b c) (hx : R.Hits {a,b,c} x c) :
    R.Tri a b x := by
  have hac := R.ind_pair_ne h.right.fst
  have hbc := R.ind_pair_ne h.snd
  have hs : {a,b} ⊆ ({a,b,c} \ {c} : Set α) :=
    pair_subset_iff.mpr ⟨⟨by simp,hac⟩,⟨by simp,hbc⟩⟩
  exact (R.tri_of_out h.fst (show x ∉ R.cl {a,b} from fun he ↦ hx (R.cl_mono hs he))).rot

omit [Finite α] in
lemma Rank.interior_of_hits (h : R.Tri a b c)
    (hx : ∀ i ∈ ({a,b,c} : Set α), R.Hits {a,b,c} x i) :
    R.Interior a b c x := by
  have ha := hx a (by simp)
  have hb := hx b (by simp)
  rw [triple_cycle] at ha
  rw [triple_cycle'] at hb
  exact ⟨support_side h (hx c (by simp)),support_side h.rot ha,support_side h.rot.rot hb⟩

omit [Finite α] in
lemma switch_partition (hv : Q ∪ P = X) (he : Disjoint Q P) (hx : x ∈ Q) (hu : u ∈ P) :
    insert u (Q \ {x}) ∪ insert x (P \ {u}) = X ∧
    Disjoint (insert u (Q \ {x})) (insert x (P \ {u})) := by
  have hd := disjoint_left.mp he
  constructor
  · rw [← hv]
    ext a
    simp
    grind
  apply disjoint_left.mpr
  intro a ha hb
  simp at ha hb
  grind

lemma triangle_blocked (hB : R.Base B) (hs : ({a,b,c} : Set α).ncard = 3)
    (hu : {a,b,c} ∪ D = B) (hd : Disjoint ({a,b,c} : Set α) D) (hc : D.ncard = 2)
    (hv : Q ∪ P = X) (he : Disjoint Q P) (hP : (R.over {a,b,c}).Base P)
    (hQ : Q.ncard = 3) (hq : Q = {x,y,z}) (hn : ¬ Last R B X) :
    ¬ (R.over D).Triangle a b c x y z := by
  intro h
  apply hn
  have h₁ := hB.complement hu hd
  have h₂ := hB.complement ((union_comm D {a,b,c}).trans hu) hd.symm
  have h₃ := ((R.over D).base_ncard h₁).symm.trans hs
  have h₄ := ((R.over _).base_ncard h₂).symm.trans hc
  refine Last.join hB hu hd hv he ?_ (Last.pair h₄ hc hP)
  rw [hq] at hQ ⊢
  exact Last.triangle h₁ h₃ hQ h

lemma failed_switch (hB : R.Base B) (hs : ({a,b,c} : Set α).ncard = 3)
    (hu : {a,b,c} ∪ D = B) (hd : Disjoint ({a,b,c} : Set α) D) (hc : D.ncard = 2)
    (hv : Q ∪ P = X) (he : Disjoint Q P) (hP : (R.over {a,b,c}).Base P)
    (hQ : Q.ncard = 3) (hfull : ∀ w ∈ X, (R.over D).Interior a b c w)
    (hx : x ∈ Q) (hu' : u ∈ P) (hP' : (R.over {a,b,c}).Base (insert x (P \ {u})))
    (hn : ¬ Last R B X) : x ∈ (R.over D).cl {u} := by
  have ht := ncard_diff_singleton_add_one hx
  obtain ⟨y,z,_,hyz⟩ := ncard_eq_two.mp (show (Q \ {x}).ncard = 2 by omega)
  have hq : Q = {x,y,z} := by rw [← hyz,insert_diff_singleton,insert_eq_of_mem hx]
  obtain ⟨hv',he'⟩ := switch_partition hv he hx hu'
  have hQ' : (insert u (Q \ {x})).ncard = 3 := by
    rw [ncard_insert_of_notMem (show u ∉ Q \ {x} from fun h ↦ disjoint_left.mp he h.1 hu')]
    omega
  have hq' : insert u (Q \ {x}) = {u,y,z} := by rw [hyz]
  have hh {i j k : α} (hw : Q = {i,j,k}) := triangle_blocked hB hs hu hd hc hv he hP hQ hw
  have hh' {i j k : α} (hw : insert u (Q \ {x}) = {i,j,k}) :=
    triangle_blocked hB hs hu hd hc hv' he' hP' hQ' hw
  have hdense (w : α) (hw : w ∈ Q) := hfull w (hv.subset (Or.inl hw))
  exact Rank.forced_point (hdense x hx) (hfull u (hv.subset (Or.inr hu')))
    (hdense y (hq.symm.subset (by simp))) (hdense z (hq.symm.subset (by simp)))
    (hh hq hn) (hh' hq' hn) (hh (hq.trans (triple_perm_left _ _ _)) hn)
    (hh' (hq'.trans (triple_perm_left _ _ _)) hn)

end Rota.Delta
