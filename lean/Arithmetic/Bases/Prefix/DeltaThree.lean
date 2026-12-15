import Arithmetic.Bases.Prefix.DeltaPlane

/-! The rank-three case by three support rotations and four different blockers. -/
noncomputable section
open Set
namespace Rota.Delta
variable {α : Type*} [Finite α] {X : Set α}

lemma four_not_three {a b c d : α} (h : X.ncard = 3)
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hd : d ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) : False := by
  have h₁ : ({a,b,c,d} : Set α) ⊆ X :=
    insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hb,pair_subset_iff.mpr ⟨hc,hd⟩⟩⟩
  have h₂ := ncard_mono h₁
  rw [ncard_insert_of_notMem (show a ∉ ({b,c,d} : Set α) by simp [hab,hac,had]),
    ncard_insert_of_notMem (show b ∉ ({c,d} : Set α) by simp [hbc,hbd]),
    ncard_pair hcd,h] at h₂
  omega

namespace Rank
variable (R : Rank α) {Y Z : Set α} {x y z a b c d u v : α}

/-- A Rota arrangement of three specified rows. -/
def Three (R : Rank α) (Z X Y : Set α) : Prop :=
  ∃ a b c x y z u v w, Z = {a,b,c} ∧ X = {x,y,z} ∧ Y = {u,v,w} ∧
    R.Tri a x u ∧ R.Tri b y v ∧ R.Tri c z w

lemma blocker (hY : R Y = 3) (hi : R Y = Y.ncard) (hz : Z = {a,b,c})
    (hx : X = {x,y,z}) (ha : R.Tri a b x) (hb : R.Tri b c y)
    (hc : R.Tri c a z) (hno : ¬ R.Three Z X Y) :
    ∃ u ∈ Y, u ∈ R.cl {a,x} ∧ u ∈ R.cl {b,y} ∧ u ∈ R.cl {c,z} := by
  by_contra! hn
  obtain ⟨u,v,w,he,hu,hv,hw⟩ := R.plane_avoid hY hi
    ha.right.fst hb.right.fst hc.right.fst
    (ha.joint {b,y} (by simp)) (hb.joint {c,z} (by simp)) (hc.joint {a,x} (by simp)) hn
  exact hno ⟨a,b,c,x,y,z,u,v,w,hz,hx,he,
    (R.tri_of_out ha.right.fst hu).rot, (R.tri_of_out hb.right.fst hv).rot,
    (R.tri_of_out hc.right.fst hw).rot⟩

lemma blocker_shift (ha : R.Tri a b x) (hb : R.Tri b c y)
    (hc : R.Tri c a z) (hl : u ∈ R.live) (ua : u ∈ R.cl {a,x})
    (ub : u ∈ R.cl {b,y}) (uc : u ∈ R.cl {c,z}) : R.Tri c a x := by
  apply R.tri_of_out ha.right.fst
  intro hh
  have h₁ := R.plane_parallel hc.right.fst ha.right.fst (hc.joint {a,x} (by simp))
    ⟨R.subset_cl _ (show c ∈ ({c,z} : Set α) by simp),hh⟩ ⟨uc,ua⟩ hl
  exact hb.left.out (R.point_in_closed ub h₁)

lemma blocker_move (h : R.Tri a b x) (hl : u ∈ R.live)
    (ha : u ∈ R.cl {a,x}) (hb : u ∈ R.cl {b,x}) : x ∈ R.cl {u} := by
  exact R.plane_parallel h.right.fst h.snd (h.joint {b,x} (by simp))
    ⟨R.subset_cl _ (by simp),R.subset_cl _ (by simp)⟩ ⟨ha,hb⟩ hl

lemma blockers_ne (hxy : R {x,y} = 2) (hx : R.Tri a b x) (hy : R.Tri c d y)
    (hl : u ∈ R.live) (ha : u ∈ R.cl {a,x}) (hb : v ∈ R.cl {b,x})
    (hc : u ∈ R.cl {c,y}) (hd : v ∈ R.cl {d,y}) : u ≠ v := by
  rintro rfl
  have h₁ := R.blocker_move hx hl ha hb
  have h₂ := R.blocker_move hy hl hc hd
  have h₃ := R.mono (pair_subset_iff.mpr ⟨h₁,h₂⟩)
  rw [R.cl_rank,hxy,show R {u} = 1 from hl] at h₃
  omega

/-- Rota's basis conjecture in rank three. -/
theorem rank_three (hn : R univ = 3) (hZ : R.Base Z) (hX : R.Base X) (hY : R.Base Y) :
    R.Three Z X Y := by
  by_contra hno
  obtain ⟨a,b,c,_,_,_,hz⟩ := ncard_eq_three.mp ((R.base_ncard hZ).trans hn)
  have h : R.Tri a b c := by
    unfold Tri
    rw [← hz]
    exact hZ.1.trans hn
  obtain ⟨x,y,z,hx,hax,hby,hcz⟩ := R.triple_initial (hX.1.trans hn) hX.2 h
  have hxyz : R.Tri x y z := by
    unfold Tri
    rw [← hx]
    exact hX.1.trans hn
  have hy := hY.1.trans hn
  have liveY : ∀ w ∈ Y, w ∈ R.live := by
    intro w hw
    simpa using R.subrank hY.2 (singleton_subset_iff.mpr hw)
  obtain ⟨u,hu,uax,uby,ucz⟩ := R.blocker hy hY.2 hz hx hax hby hcz hno
  have lu := liveY u hu
  have hcx := R.blocker_shift hax hby hcz lu uax uby ucz
  have hay := R.blocker_shift hby hcz hax lu uby ucz uax
  have hbz := R.blocker_shift hcz hax hby lu ucz uax uby
  obtain ⟨v,hv,vay,vbz,vcx⟩ := R.blocker hy hY.2 hz
    (hx.trans (triple_cycle x y z)) hay hbz hcx hno
  have lv := liveY v hv
  have hcy := R.blocker_shift hay hbz hcx lv vay vbz vcx
  have haz := R.blocker_shift hbz hcx hay lv vbz vcx vay
  have hbx := R.blocker_shift hcx hay hbz lv vcx vay vbz
  obtain ⟨w,hw,waz,wbx,wcy⟩ := R.blocker hy hY.2 hz
    (hx.trans (triple_cycle' x y z)) haz hbx hcy hno
  have lw := liveY w hw
  obtain ⟨t,ht,tax,tbz,tcy⟩ := R.blocker hy hY.2 hz
    (hx.trans (triple_perm_right x y z)) hax hbz hcy hno
  exact four_not_three ((R.base_ncard hY).trans hn) hu hv hw ht
    (R.blockers_ne hxyz.fst hcx.left hay.left lu uax vcx uby vay)
    (R.blockers_ne hxyz.fst hax hby lu uax wbx uby wcy)
    (R.blockers_ne hxyz.snd hby hbz.left lu uby tcy ucz tbz)
    (R.blockers_ne hxyz.fst hbx.left hcy.left lv vcx wbx vay wcy)
    (R.blockers_ne hxyz.fst hcx hcy.left lv vcx tax vay tcy)
    (R.blockers_ne hxyz.right.fst hax.left haz lw wbx tax waz tbz)

end Rank
end Rota.Delta
