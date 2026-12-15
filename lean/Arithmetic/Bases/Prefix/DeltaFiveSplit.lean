import Arithmetic.Bases.Prefix.DeltaFiveBridge

/-! Realize an arbitrary symmetric exchange of the first distinguished
    row, together with any disjoint ordinary pair. -/
noncomputable section
open Set Function
namespace Rota.Delta.Five
open Rota.Juno

variable {α : Type*} [Finite α] {M : Rank α} {E D U L T : Set α}
  {B : I → Set α} {p q u : I → α} {a b c v w : α}

lemma plan_of_fill (he : Blocks M E D U) (hb : Bases M B)
    (hu : BijOn ![c,v,w] univ U)
    (ha : a ∈ B 0) (hb' : b ∈ B 0) (hab : a ≠ b)
    (h0 : (M.over {v,w}).Base (B 0 \ {a,b}))
    (hf : Fill (M.over D) (M.res {c,w} (B 1)) (M.res {c,v} (B 2)) a b) :
    ∃ p q u, Plan M B D U p q u ∧ p 0 = a ∧ q 0 = b := by
  have h₀ : U \ {c} = {v,w} := triple_drop hu 0
  have h₁ : U \ {v} = {w,c} := triple_drop hu 1
  have h₂ : U \ {w} = {c,v} := triple_drop hu 2
  have hcw : M {c,w} = 2 := by rw [pair_comm,← h₁]; exact he.rankDrop hu 1
  have hcv : M {c,v} = 2 := by rw [← h₂]; exact he.rankDrop hu 2
  obtain ⟨x,x',y,y',hx,hy,h,h'⟩ := hf
  obtain ⟨h1,h1',hxx,hX⟩ := (M.res_pair_iff (hb 1) hcw).mp hx
  obtain ⟨h2,h2',hyy,hY⟩ := (M.res_pair_iff (hb 2) hcv).mp hy
  refine ⟨![a,x,y],![b,x',y'],![c,v,w],⟨hu,?_,?_,?_,?_⟩,rfl,rfl⟩
  · intro i
    fin_cases i
    · exact ⟨ha,hb',hab⟩
    · exact ⟨h1,h1',hxx⟩
    · exact ⟨h2,h2',hyy⟩
  · rw [range3]
    exact h
  · rw [range3]
    exact h'
  intro i
  fin_cases i
  · change (M.over (U \ {c})).Base (B 0 \ {a,b})
    rwa [h₀]
  · change (M.over (U \ {v})).Base (B 1 \ {x,x'})
    rwa [h₁,pair_comm]
  change (M.over (U \ {w})).Base (B 2 \ {y,y'})
  rwa [h₂]

lemma plan_of_pair (complete : CompleteStatement α)
    (he : Blocks M E D U) (hb : Bases M B)
    (hl : L ⊆ B 0) (hl₂ : L.ncard = 2) (ht : T ⊆ U) (ht₂ : T.ncard = 2)
    (hf : M.Base ((E \ T) ∪ L)) (hg : M.Base ((B 0 \ L) ∪ T)) :
    ∃ p q u, Plan M B D U p q u ∧ {p 0,q 0} = L := by
  have ht₁ : (U \ T).ncard = 1 := by
    have hh := ncard_diff_add_ncard_of_subset ht
    rw [he.three,ht₂] at hh
    omega
  obtain ⟨c,hc⟩ := ncard_eq_one.mp ht₁
  have hct : c ∉ T := (show c ∈ U \ T by rw [hc]; simp).2
  have hu : U = insert c T := by rw [← singleton_union,← hc,diff_union_of_subset ht]
  have hev : E \ T = D ∪ {c} := by
    rw [← hc]
    rw [← he.union]
    ext x
    have hh : x ∈ D → x ∉ U := fun hx ↦ disjoint_left.mp he.disj hx
    have hh' : x ∈ T → x ∈ U := fun hx ↦ ht hx
    simp only [mem_diff,mem_union]
    grind
  have hQ : M.over D U = 3 := by
    have hh := M.over_add D U
    rw [he.union,he.base.1,he.five,he.rankD] at hh
    omega
  have hA : M.over D (L ∪ {c}) = 3 := by
    have hh := M.over_add D (L ∪ {c})
    rw [union_comm L,← union_assoc,← hev,hf.1,he.five,he.rankD] at hh
    rw [union_comm L]
    omega
  have hN : (M.over T).Base (B 0 \ L) := by
    have hh := M.over_add T (B 0 \ L)
    rw [union_comm,hg.1,he.five,he.rankPair ht ht₂] at hh
    have hh' := M.over_univ T
    rw [he.five,he.rankPair ht ht₂] at hh'
    have hc' := ncard_diff_add_ncard_of_subset hl
    rw [M.base_ncard (hb 0),he.five] at hc'
    exact ⟨by omega,by omega⟩
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp hl₂
  obtain ⟨v,w,hvw,rfl⟩ := ncard_eq_two.mp ht₂
  obtain ⟨ha,hb'⟩ := pair_subset_iff.mp hl
  have hcv : c ≠ v := fun h ↦ hct (h ▸ mem_insert _ _)
  have hcw : c ≠ w := fun h ↦ hct (by simp [h])
  rw [hu] at hQ
  rw [insert_union,singleton_union] at hA
  obtain ⟨p,q,u,h,hp,hq⟩ : ∃ p q u, Plan M B D U p q u ∧ p 0 = a ∧ q 0 = b := by
    rcases complete (hb 1) (hb 2) he.five he.rankD hQ hA with h|h
    · exact plan_of_fill he hb (by rw [hu]; exact triple_bij hcv hcw hvw)
        ha hb' hab hN h
    exact plan_of_fill he hb (by rw [hu,pair_comm v w]; exact triple_bij hcw hcv hvw.symm)
      ha hb' hab (by rwa [pair_comm w v]) h
  exact ⟨p,q,u,h,by rw [hp,hq]⟩

lemma blocks_of_pair (he : M.Base E) (h5 : E.ncard = 5)
    (hd : D ⊆ E) (hd₂ : D.ncard = 2) : Blocks M E D (E \ D) := by
  have hh := ncard_diff_add_ncard_of_subset hd
  exact ⟨he,union_diff_cancel hd,disjoint_sdiff_right,hd₂,by omega⟩

lemma exists_plan (complete : CompleteStatement α) (he : M.Base E) (h5 : E.ncard = 5)
    (hb : Bases M B) : ∃ D U p q u, Blocks M E D U ∧ Plan M B D U p q u := by
  have hr := (M.base_ncard he).symm.trans h5
  obtain ⟨L,hl,hl₂⟩ := exists_subset_card_eq (show 2 ≤ (B 0).ncard by
    rw [M.base_ncard (hb 0),hr]; decide)
  obtain ⟨T,ht,ht₂,hf,hg⟩ := Rank.symmetric_partition (hb 0) he hl
  rw [hl₂] at ht₂
  obtain ⟨D,hd,hd₂⟩ := exists_subset_card_eq (show 2 ≤ (E \ T).ncard by
    have hh := ncard_diff_add_ncard_of_subset ht
    omega)
  have hdt := blocks_of_pair he h5 (hd.trans diff_subset) hd₂
  have ht' : T ⊆ E \ D := fun t h ↦ ⟨ht h,fun h' ↦ (hd h').2 h⟩
  obtain ⟨p,q,u,h,_⟩ := plan_of_pair complete hdt hb hl hl₂ ht' ht₂ hf hg
  exact ⟨_,_,p,q,u,hdt,h⟩

end Rota.Delta.Five
