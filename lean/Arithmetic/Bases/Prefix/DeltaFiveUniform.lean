import Arithmetic.Bases.Prefix.DeltaFiveSplit

/-! The exceptional outcome for all symmetric exchanges forces each
    distinguished row to stay simple after contracting any three
    ordinary labels. -/
noncomputable section
open Set Function
namespace Rota.Delta.Five
open Rota.Juno

variable {α : Type*} [Finite α] {M : Rank α} {E D U X : Set α}
  {B : I → Set α} {p q u : I → α}

def Good (M : Rank α) (E X : Set α) : Prop :=
  ∀ P ⊆ X, P.ncard = 2 → ∀ D ⊆ E, D.ncard = 2 → M.Base ((E \ D) ∪ P)

def Simple (M : Rank α) (B : I → Set α) : Prop :=
  ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → M {x,y} = 2

lemma good_first (bridge : BridgeStatement α) (complete : CompleteStatement α)
    (he : M.Base E) (h5 : E.ncard = 5) (hb : Bases M B) (hbad : ¬ Solved M E B) :
    Good M E (B 0) := by
  apply two_bases he (hb 0) h5
  intro L hl hl₂ T ht ht₂ hf hg P hp hp₂ D hd hd₂
  have hdt := blocks_of_pair he h5 (hd.trans diff_subset) hd₂
  have ht' : T ⊆ E \ D := fun t h ↦ ⟨ht h,fun h' ↦ (hd h').2 h⟩
  obtain ⟨p,q,u,h,heq⟩ := plan_of_pair complete hdt hb hl hl₂ ht' ht₂ hf hg
  have hs := (exceptional_of_plan bridge hdt h hbad).simple 0
  rw [rest,heq] at hs
  obtain ⟨x,y,hxy,rfl⟩ := ncard_eq_two.mp hp₂
  obtain ⟨hx,hy⟩ := pair_subset_iff.mp hp
  apply M.base_of_span
  · rw [← M.over_add,hs x hx y hy hxy,hdt.rankU,hdt.five]
  exact (ncard_union_le _ _).trans (by rw [hdt.three,ncard_pair hxy,hdt.five])

lemma good_all (bridge : BridgeStatement α) (complete : CompleteStatement α)
    (he : M.Base E) (h5 : E.ncard = 5) (hb : Bases M B) (hbad : ¬ Solved M E B) :
    ∀ i, Good M E (B i) := by
  intro i
  let e := Equiv.swap (0:I) i
  have hh : ¬ Solved M E (B ∘ e) := fun h ↦ hbad (Solved.relabel e h)
  have hb' : Bases M (B ∘ e) := fun j ↦ hb _
  simpa only [comp_apply,e,Equiv.swap_apply_left] using good_first bridge complete he h5 hb' hh

lemma Good.pair (h : Good M E X) (he : M.Base E) (h5 : E.ncard = 5)
    {x y : α} (hx : x ∈ X) (hy : y ∈ X) (hxy : x ≠ y) (hd : D ⊆ E) (hd₂ : D.ncard = 2) :
    M.over (E \ D) {x,y} = 2 := by
  have hf := h _ (pair_subset_iff.mpr ⟨hx,hy⟩) (ncard_pair hxy) D hd hd₂
  have hh := M.over_add (E \ D) {x,y}
  have hdt := blocks_of_pair he h5 hd hd₂
  rw [hf.1,hdt.rankU,hdt.five] at hh
  omega

lemma Blocks.simpleR (he : Blocks M E D U) (h : ∀ i, Good M E (B i)) :
    Simple (M.over U) B := by
  have h5 := (M.base_ncard he.base).trans he.five
  have heq : E \ D = U := by
    rw [← he.union]
    ext x
    have hh : x ∈ D → x ∉ U := fun hx ↦ disjoint_left.mp he.disj hx
    simp only [mem_diff,mem_union]
    grind
  rw [← heq]
  exact fun i _ hx _ hy hxy ↦ (h i).pair he.base h5 hx hy hxy he.subD he.two

lemma Blocks.simpleQ (he : Blocks M E D U) (h : ∀ i, Good M E (B i)) :
    Simple (M.over D) B := by
  have h5 := (M.base_ncard he.base).trans he.five
  obtain ⟨T,ht,ht₂⟩ := exists_subset_card_eq (show 2 ≤ U.ncard by rw [he.three]; decide)
  have hs : D ⊆ E \ T :=
    fun _ hd ↦ ⟨he.subD hd,fun ht' ↦ disjoint_left.mp he.disj hd (ht ht')⟩
  intro i x hx y hy hxy
  have hp := (h i).pair he.base h5 hx hy hxy (ht.trans he.subU) ht₂
  exact ((M.over D).pair _ _).antisymm (hp.ge.trans (M.over_anti hs _))

lemma Chosen.rest_size (h : Chosen B p q) (hb : Bases M B) (hr : M univ = 5) (i : I) :
    (rest B p q i).ncard = 3 := by
  obtain ⟨hp,hq,hpq⟩ := h i
  have hh := ncard_diff_add_ncard_of_subset (pair_subset_iff.mpr ⟨hp,hq⟩)
  rw [ncard_pair hpq,M.base_ncard (hb _),hr] at hh
  unfold rest
  omega

lemma Simple.rank (h : Simple M B) {i : I} (hs : X ⊆ B i) (hc : 2 ≤ X.ncard) :
    2 ≤ M X := by
  obtain ⟨x,hx,y,hy,hxy⟩ := (one_lt_ncard).mp (show 1 < X.ncard by omega)
  exact M.rank_two_iff.mpr ⟨x,hx,y,hy,h i x (hs hx) y (hs hy) hxy⟩

lemma Simple.some_lift (h : Simple (M.over U) B) (he : Blocks M E D U)
    (hb : Bases M B) (hu : BijOn u univ U) {i : I} (hs : X ⊆ B i) (hc : X.ncard = 3) :
    ∃ j, (lifts M U u j).Base X := by
  have h₁ := h.rank hs (by omega)
  have h₂ := M.over_add U X
  have h₃ := M.over_add X U
  have hx : M X = 3 := (M.subrank (hb i).2 hs).trans hc
  rw [he.rankU] at h₂
  rw [hx,union_comm] at h₃
  obtain ⟨v,hv,w,hw,hvw⟩ := (M.over X).rank_two_iff.mp (show 2 ≤ (M.over X) U by omega)
  have hsub : ({v,w} : Set α) ⊆ U := pair_subset_iff.mpr ⟨hv,hw⟩
  have hpair : ({v,w} : Set α).ncard = 2 := ncard_pair ((M.over X).ind_pair_ne hvw)
  obtain ⟨c,hc'⟩ := ncard_eq_one.mp (show (U \ {v,w}).ncard = 1 by
    have hh := ncard_diff_add_ncard_of_subset hsub
    rw [he.three,hpair] at hh
    omega)
  obtain ⟨j,_,hj⟩ := hu.surjOn (show c ∈ U from (show c ∈ U \ {v,w} by rw [hc']; simp).1)
  have heq : U \ {u j} = {v,w} := by rw [hj,← hc',diff_diff_cancel_left hsub]
  have hh := M.over_add X {v,w}
  rw [hx,hvw,union_comm] at hh
  have hh' := M.over_add {v,w} X
  rw [he.rankPair hsub hpair] at hh'
  refine ⟨j,⟨?_,?_⟩⟩
  · rw [he.totalN hu,lifts,heq]
    omega
  rw [hc,lifts,heq]
  omega

end Rota.Delta.Five
