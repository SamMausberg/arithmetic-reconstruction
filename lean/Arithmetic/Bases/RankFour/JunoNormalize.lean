import Arithmetic.Bases.RankFour.JunoFacts
import Mathlib.Data.Fintype.Perm

/-! Normal forms of the three rows in the rank-two quotient. -/

noncomputable section
open Set
namespace Rota.Juno.Logic
open Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {T : Set α} {f g : I → α}

structure Ordered (R : Rank α) (f : I → α) : Prop where
  start : R {f 0,f 1} = 2
  last : R {f 0,f 2} = 2 → R {f 1,f 2} = 2

def Full (R : Rank α) (f : I → α) : Prop :=
  ∀ i j, i ≠ j → R {f i,f j} = 2

def activeSet (R : Rank α) (f : I → α) : Set I :=
  {i | i ≠ 2 ∨ R {f 0,f 2} = 2}

def Compatible (R : Rank α) (f g : I → α) : Prop :=
  ∀ i ∈ activeSet R f, ∀ j, i ≠ j → R {f i,g j} = 2

omit [Finite α] in
lemma Ordered.full (ho : Ordered R f) (ht : R {f 0,f 2} = 2) : Full R f := by
  have h₁ := ho.start
  have h₂ := ho.last ht
  intro i j hn
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
  all_goals first | exact (hn rfl).elim | assumption | rw [pair_comm]; assumption

omit [Finite α] in
lemma Ordered.pair (ho : Ordered R f) {i j : I}
    (hi : i ∈ activeSet R f) (hj : j ∈ activeSet R f) (hne : i ≠ j) :
    R {f i,f j} = 2 := by
  by_cases h : R {f 0,f 2} = 2
  · exact ho.full h i j hne
  have hi' := (show i ≠ 2 ∨ _ from hi).resolve_right h
  have hj' := (show j ≠ 2 ∨ _ from hj).resolve_right h
  have hh := ho.start
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
  all_goals first | exact (hi' rfl).elim | exact (hj' rfl).elim | exact (hne rfl).elim | assumption | rw [pair_comm]; assumption

omit [Finite α] in
lemma Ordered.live (ho : Ordered R f) {i : I} (hi : i ∈ activeSet R f) :
    f i ∈ R.live := by
  by_cases h : i = 0
  · exact h.symm ▸ (R.pair_live ho.start).1
  · have ha : (0 : I) ∈ activeSet R f := Or.inl (by decide)
    exact (R.pair_live (ho.pair hi ha h)).1

omit [Finite α] in
lemma Full.live (hg : Full R g) (i : I) : g i ∈ R.live := by
  by_cases h : i = 0
  · exact h.symm ▸ (R.pair_live (hg 0 1 (by decide))).1
  · exact (R.pair_live (hg i 0 h)).1

omit [Finite α] in
lemma Full.ord (hg : Full R g) : Ordered R g :=
  ⟨hg 0 1 (by decide), fun _ ↦ hg 1 2 (by decide)⟩

omit [Finite α] in
lemma Full.comp (hg : Full R g) (e : Equiv.Perm I) : Full R (g ∘ e) :=
  fun i j hn ↦ hg (e i) (e j) (e.injective.ne hn)

def list3 (a b c : α) (i : I) : α := if i = 0 then a else if i = 1 then b else c

omit [Finite α] in
lemma list3_bij {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    BijOn (list3 a b c) univ {a,b,c} := by
  have h : list3 a b c '' univ = {a,b,c} := by rw [image_univ,range3]; rfl
  refine ⟨?_,?_,h.ge⟩
  · intro i hi
    exact h.subset (mem_image_of_mem _ hi)
  · intro i _ j _ he
    rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl
    all_goals first | rfl | exact (hab he).elim | exact (hac he).elim | exact (hbc he).elim | exact (hab he.symm).elim | exact (hac he.symm).elim | exact (hbc he.symm).elim

lemma order_row (ht : T.ncard = 3) (hr : R T = 2) :
    ∃ g : I → α, BijOn g univ T ∧ Ordered R g := by
  obtain ⟨a,ha,b,hb,hab⟩ := R.rank_two_iff.mp hr.ge
  have hn := R.ind_pair_ne hab
  have hs : ¬ T ⊆ ({a,b} : Set α) := by
    intro he
    have := ncard_mono he
    rw [ncard_pair hn] at this
    omega
  obtain ⟨c,hc,he⟩ := Set.not_subset.mp hs
  have hac : a ≠ c := fun h ↦ he (by simp [h])
  have hbc : b ≠ c := fun h ↦ he (by simp [h])
  have hsub : ({a,b,c} : Set α) ⊆ T :=
    insert_subset_iff.mpr ⟨ha,pair_subset_iff.mpr ⟨hb,hc⟩⟩
  have heq : ({a,b,c} : Set α) = T := by
    by_contra h
    have hl := ncard_lt_ncard (ssubset_of_subset_of_ne hsub h)
    have h₃ : ({a,b,c} : Set α).ncard = 3 := ncard_eq_three.mpr ⟨a,b,c,hn,hac,hbc,rfl⟩
    omega
  by_cases h : R {a,c} = 2 → R {b,c} = 2
  · exact ⟨list3 a b c,heq ▸ list3_bij hn hac hbc,hab,h⟩
  · have h' : R {b,c} = 2 → R {a,c} = 2 := by tauto
    have heq' : ({b,a,c} : Set α) = T :=
      (show ({b,a,c} : Set α) = {a,b,c} by ext; simp; tauto).trans heq
    exact ⟨list3 b a c,heq' ▸ list3_bij hn.symm hbc hac,(pair_comm a b) ▸ hab,h'⟩

lemma order_match (hf : Ordered R f) (hg : Full R g) :
    ∃ e : Equiv.Perm I, Compatible R f (g ∘ e) := by
  classical
  let pts (e : Equiv.Perm I) : Set I := {i | i ∈ activeSet R f ∧ R {f i,g (e i)} ≠ 2}
  obtain ⟨e,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Equiv.Perm I))
    (fun e ↦ (pts e).ncard) Finset.univ_nonempty
  refine ⟨e,?_⟩
  intro i hi j hj
  change R {f i,g (e j)} = 2
  by_contra hn
  let e' := (Equiv.swap i j).trans e
  have h₁ : i ∉ pts e := by
    rintro ⟨-,h⟩
    have he := R.cl_congr (hf.live hi) (hg.live _) h
    have he' := R.cl_congr (hf.live hi) (hg.live _) hn
    exact (R.pair_cl_iff (hg.live _) (hg.live _)).mp
      (hg (e i) (e j) (e.injective.ne hj)) (he.symm.trans he')
  have h₂ : j ∉ pts e := by
    rintro ⟨hj',h⟩
    have he := R.cl_congr (hf.live hj') (hg.live _) h
    have he' := R.cl_congr (hf.live hi) (hg.live _) hn
    exact (R.pair_cl_iff (hf.live hi) (hf.live hj')).mp (hf.pair hi hj' hj) (he'.trans he.symm)
  have hs : pts e ⊆ pts e' := by
    intro k hk
    have hki : k ≠ i := fun h ↦ h₁ (h ▸ hk)
    have hkj : k ≠ j := fun h ↦ h₂ (h ▸ hk)
    have he : e' k = e k := by simp [e', Equiv.swap_apply_of_ne_of_ne hki hkj]
    exact ⟨hk.1,by rw [he]; exact hk.2⟩
  have hi' : i ∈ pts e' := ⟨hi,by simpa [e'] using hn⟩
  have hlt := ncard_lt_ncard (show pts e ⊂ pts e' from ⟨hs,fun h ↦ h₁ (h hi')⟩)
  exact (not_le_of_gt hlt) (hm e' (Finset.mem_univ _))

end Rota.Juno.Logic
