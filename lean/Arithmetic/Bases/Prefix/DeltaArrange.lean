import Arithmetic.Bases.Prefix.DeltaTests

/-! Construct a matched cyclic order passing both tests in all ranks
    at least five. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B A D Z P Q : Set α}
  {n : ℕ} [NeZero n]

def Ordered (R : Rank α) (B Z : Set α) (n : ℕ) : Prop :=
  ∃ (t : ZMod n → α) (f : α → α), BijOn t univ B ∧ Matched R B Z f ∧ Tests R B t f

lemma ordered_large [Nonempty α] (hn : B.ncard = n) (h₆ : 6 ≤ n)
    (hB : R.Base B) (hu : A ∪ D = B) (hd : Disjoint A D)
    (hv : P ∪ Q = Z) (he : Disjoint P Q)
    (hp : (R.over (B \ A)).Base P) (hq : (R.over (B \ D)).Base Q)
    (hA : 3 ≤ A.ncard) (hD : 3 ≤ D.ncard) : Ordered R B Z n := by
  have ha : A ⊆ B := subset_union_left.trans hu.subset
  have hd' : D ⊆ B := subset_union_right.trans hu.subset
  obtain ⟨x,hx⟩ := Rank.match_block hB ha hp
  obtain ⟨y,hy⟩ := Rank.match_block hB hd' hq
  obtain ⟨f,hf,hfx,hfy⟩ := hx.join hy hu hd hv he
  rw [← hx.1.image_eq,← image_congr hfx] at hp
  rw [← hy.1.image_eq,← image_congr hfy] at hq
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc,h⟩ := good_in_block hB ha hp hA
  obtain ⟨d,hd',e,he,w,hw,hde,hdw,hew,h'⟩ := good_in_block hB hd' hq hD
  obtain ⟨t,ht,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
    order_six hn h₆ hu hd ha hb hc hd' he hw hab hac hbc hde hdw hew
  exact ⟨t,f,ht,hf,Tests.of_six hd ha hb hc hd' he hw h₀ h₁ h₂ h₃ h₄ h₅ h h'⟩

lemma ordered_five [Nonempty α] (hn : B.ncard = n) (h₅ : n = 5)
    (hB : R.Base B) (hu : A ∪ D = B) (hd : Disjoint A D)
    (hv : P ∪ Q = Z) (he : Disjoint P Q)
    (hp : (R.over (B \ A)).Base P) (hq : (R.over (B \ D)).Base Q)
    (hA : A.ncard = 3) (hD : D.ncard = 2) : Ordered R B Z n := by
  have ha : A ⊆ B := subset_union_left.trans hu.subset
  have hd' : D ⊆ B := subset_union_right.trans hu.subset
  obtain ⟨a,ha',happ⟩ := Rank.first_exists hB ha hp hA
  obtain ⟨y,hy⟩ := Rank.match_block hB hd' hq
  obtain ⟨d,e,hpair,hde,hgood⟩ := hy.choose_pair hB hd' hq hD (ha ha')
  have hd₀ := hpair.symm.subset (mem_insert _ _)
  have he₀ := hpair.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  obtain ⟨x,b,c,hx,hbc,hne,h,h'⟩ := happ d (hd' hd₀)
  have hb := hbc.symm.subset (mem_insert _ _)
  have hc := hbc.symm.subset (mem_insert_of_mem _ (mem_singleton _))
  have hab : a ≠ b := Ne.symm (show b ≠ a from hb.2)
  have hac : a ≠ c := Ne.symm (show c ≠ a from hc.2)
  obtain ⟨t,ht,h₀,h₁,h₂,h₃,h₄⟩ :=
    order_five hn h₅.ge hu hd ha' hb.1 hc.1 hd₀ he₀ hab hac hne hde
  obtain ⟨f,hf,hfx,hfy⟩ := hx.join hy hu hd hv he
  refine ⟨t,f,ht,hf,Tests.of_five h₅ hd ha' hb.1 hc.1 hd₀ he₀ hab hac h₀ h₁ h₂ h₃ h₄ ?_ ?_ ?_⟩
  · rw [Rank.Good,hfx _ ha',hfx _ hb.1]; exact h
  · rw [Rank.Good,hfx _ hb.1,hfx _ hc.1]; exact h'
  · rw [Rank.Good,hfy _ hd₀,hfy _ he₀]; exact hgood

/-- The order is determined using only the restriction to the two bases. -/
theorem ordered (hn : B.ncard = n) (h₅ : 5 ≤ n) (hB : R.Base B) (hZ : R.Base Z) :
    Ordered R B Z n := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := (two_lt_ncard_iff).mp
    (show 2 < B.ncard by omega)
  letI : Nonempty α := ⟨a⟩
  let A : Set α := {a,b,c}
  have hA : A.ncard = 3 := ncard_eq_three.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
  have hs : A ⊆ B := insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc⟩⟩
  have hu := union_diff_cancel hs
  obtain ⟨P,Q,hv,he,hp,hq⟩ := Rank.partition_exchange hB hZ hu disjoint_sdiff_right
  have hq' : (R.over (B \ (B \ A))).Base Q := by rwa [diff_diff_cancel_left hs]
  have ht := ncard_diff_add_ncard_of_subset hs
  by_cases h : n = 5
  · exact ordered_five hn h hB hu disjoint_sdiff_right hv he hp hq' hA (by omega)
  exact ordered_large hn (by omega) hB hu disjoint_sdiff_right hv he hp hq' hA.ge (by omega)

theorem prefix_aggregate (hn : B.ncard = n) (h₅ : 5 ≤ n) (hB : R.Base B) (hZ : R.Base Z) :
    ∃ (t : ZMod n → α) (f : α → α), BijOn t univ B ∧ Matched R B Z f ∧
    (∀ i, R (prefColumn B t f i) + 2 = n ∧ R (prefColumn B t f i) = (prefColumn B t f i).ncard) ∧
    (∀ S, 2 * R S ≤ ∑ i, R.over (prefColumn B t f i) S) := by
  obtain ⟨t,f,ht,hf,h⟩ := ordered hn h₅ hB hZ
  refine ⟨t,f,ht,hf,?_,h.aggregate h₅ hB ht hf⟩
  intro i
  have hr := prefColumn_rank h₅ hB ht hf i
  exact ⟨hr.1.trans ((R.base_ncard hB).symm.trans hn),hr.2⟩

end Rota.Delta
