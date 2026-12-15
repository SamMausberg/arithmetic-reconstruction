import Arithmetic.Bases.RepeatedPoints.RotaFullRed
import Arithmetic.Bases.RepeatedPoints.RotaFullOffers
import Arithmetic.Bases.RepeatedPoints.RotaFullPickSteady
import Arithmetic.Bases.RepeatedPoints.RotaFullActiveTests

/-! Trim only unflagged offers and encode the retained sets by a partial
action. The discarded labels are too few to disturb weight balance. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full.Pick

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

omit [Fintype ι] [Fintype β] in
lemma encode (K : ι → Block L h → Set β)
    (hu : ∀ i p s t, p ∈ K i s → p ∈ K i t → s = t) :
    ∃ Z : Action β ι L h, ∀ i p s, Z i p = some s ↔ p ∈ K i s := by
  let Z : Action β ι L h :=
    fun i p ↦ if h : ∃ s, p ∈ K i s then some h.choose else none
  refine ⟨Z,fun i p s ↦ ?_⟩
  unfold Z
  split
  · rename_i h
    rw [Option.some.injEq]
    exact ⟨fun he ↦ he ▸ h.choose_spec,fun hs ↦ hu i p _ _ h.choose_spec hs⟩
  · rename_i h
    exact ⟨fun hc ↦ (nomatch hc), fun hs ↦ False.elim (h ⟨s,hs⟩)⟩

def taken (Z : Action β ι L h) (i : ι) : Set β := {p | Z i p ≠ none}

variable (X : Config M B n d L h k m)

structure Saved (g : Outcome ι β h) (Z : Action β ι L h) : Prop where
  offered : ∀ i p s, Z i p = some s → s ∈ X.free i ∧ p ∈ raw X g i (slot s)
  count : ∀ i, ∀ s ∈ X.free i, (placed B Z i s).ncard = X.size s
  retains : Retains X g Z

lemma save {g : Outcome ι β h} (he : Enough X g) : ∃ Z, Saved X g Z := by
  have hK (i : ι) (s : Block L h) :
      ∃ K : Set β, (∀ p ∈ K, s ∈ X.free i ∧ p ∈ raw X g i (slot s)) ∧
        (s ∈ X.free i → flag X g i (slot s) ⊆ K ∧ K.ncard = X.size s) := by
    by_cases hs : s ∈ X.free i
    · obtain ⟨K,hf,hr,hc⟩ := Set.exists_subsuperset_card_eq (flag_sub X g i (slot s))
        (he i s hs).2.2 (he i s hs).1
      exact ⟨K, fun _ hp ↦ ⟨hs,hr hp⟩, fun _ ↦ ⟨hf,hc⟩⟩
    · exact ⟨∅,by simp [hs]⟩
  choose K hr hf using hK
  have hu (i : ι) (p : β) (s t : Block L h) (hs : p ∈ K i s) (ht : p ∈ K i t) : s = t := by
    obtain ⟨h₁,_,hs'⟩ := hr i s p hs
    obtain ⟨h₂,_,ht'⟩ := hr i t p ht
    have hreg : s.1.1 = t.1.1 := X.active_unique h₁ h₂
    have hz := offer_unique hs' ht'
    exact (splitBlock L h).injective (Prod.ext hreg hz)
  obtain ⟨Z,hZ⟩ := encode K hu
  refine ⟨Z,fun i p s hp ↦ hr i s p ((hZ i p s).mp hp),?_,?_⟩
  · intro i s hs
    have hplaced : placed B Z i s = K i s := by
      ext p
      exact ⟨fun hp ↦ (hZ i p s).mp hp.2, fun hp ↦
        ⟨X.base_sub i (X.eligible_sub i (hr i s p hp).2.1), (hZ i p s).mpr hp⟩⟩
    rw [hplaced]
    exact (hf i s hs).2
  · exact fun i s hs p hp ↦ (hZ i p s).mpr ((hf i s hs).1 hp)

variable {g : Outcome ι β h} {Z : Action β ι L h}

lemma taken_sub (H : Saved X g Z) (i : ι) : taken Z i ⊆ chosen X g i := by
  intro p hp
  change Z i p ≠ none at hp
  obtain ⟨s,hs⟩ := Option.ne_none_iff_exists'.mp hp
  exact raw_sub X g i (slot s) (H.offered i p s hs).2

lemma chosen_sub (g : Outcome ι β h) (i : ι) : chosen X g i ⊆ X.base i :=
  fun _ hp ↦ X.eligible_sub _ hp.1

lemma discarded (H : Saved X g Z) (he : Enough X g) (i : ι) :
    ((chosen X g i \ taken Z i).ncard:ℝ) ≤ 2*(n:ℝ)/k := by
  let C (s : Block L h) :=
    if s ∈ X.free i then raw X g i (slot s) \ placed B Z i s else ∅
  have hcov : ∀ p ∈ chosen X g i \ taken Z i, ∃ s, p ∈ C s := by
    rintro p ⟨⟨hp,hg⟩,hz⟩
    obtain ⟨r,hr,_⟩ := (X.eligible_info hp).2.2
    obtain ⟨⟨z,b⟩,h⟩ := Option.ne_none_iff_exists'.mp hg
    have hf : blockAt r z ∈ X.free i := hr
    refine ⟨blockAt r z, ?_⟩
    rw [show C (blockAt r z) = _ from if_pos hf,slot_of]
    refine ⟨⟨hp,?_⟩,?_⟩
    · cases b <;> simp [offers,h]
    · intro ha
      exact hz (show Z i p ≠ none by rw [ha.2]; simp)
  have hb (s) : ((C s).ncard:ℝ) ≤ 3*((n:ℝ)/k^4) := by
    by_cases hs : s ∈ X.free i
    · have hsub : placed B Z i s ⊆ raw X g i (slot s) := fun p hp ↦ (H.offered i p s hp.2).2
      have h₀ := Set.ncard_diff_add_ncard_of_subset hsub
      rw [H.count i s hs] at h₀
      have h₁ : ((C s).ncard:ℝ) + X.size s = (raw X g i (slot s)).ncard := by
        unfold C
        rw [if_pos hs]
        exact_mod_cast h₀
      linarith only [h₁,(he i s hs).2.1]
    · simp only [C,if_neg hs,ncard_empty,Nat.cast_zero]
      positivity
  calc
    _ ≤ ∑ s, ((C s).ncard:ℝ) := cover_card _ C hcov
    _ ≤ ∑ _s : Block L h, 3*((n:ℝ)/k^4) := Finset.sum_le_sum fun s _ ↦ hb s
    _ = (k:ℝ)*(3*((n:ℝ)/k^4)) := by
      rw [Finset.sum_const,Finset.card_univ,X.par.card_block,nsmul_eq_mul]
    _ ≤ _ := by
      have hk := X.par.rkp
      have hn := X.par.rnp
      have h₂ := pow_le_pow_left₀ (by norm_num) X.par.rk 2
      field_simp
      linarith only [h₂]

lemma trimmed_steady (Y : Template X) (H : Saved X g Z) (he : Enough X g)
    (ht : Tracks X Y g) (i : ι) :
    X.steady Y.w i (X.base i ∩ {p | Z i p = none}) (tol n k L 170) := by
  have h₁ := taken_sub X H i
  have h₂ := chosen_sub X g i
  have h₃ : chosen X g i \ taken Z i ⊆ X.base i := diff_subset.trans h₂
  have h₄ := steady_small X Y h₃ (discarded X H he i)
  have h₅ := steady_diff X Y diff_subset (tracks_steady X Y ht i) h₄
  have hr : chosen X g i \ (chosen X g i \ taken Z i) = taken Z i := by
    ext p
    exact ⟨fun hp ↦ by_contra fun hp' ↦ hp.2 ⟨hp.1,hp'⟩,
      fun hp ↦ ⟨h₁ hp,fun hh ↦ hh.2 hp⟩⟩
  rw [hr] at h₅
  have h₆ := steady_diff X Y (h₁.trans h₂) (Y.steady i) h₅
  have hb : X.base i \ taken Z i = X.base i ∩ {p | Z i p = none} := by
    ext p
    simp [taken]
  rw [hb] at h₆
  refine steady_mono X Y h₆ ?_
  linarith only [tol_jump X.par (a:=170) (b:=180) (by decide) (by decide)]

end Rota.Full.Pick
