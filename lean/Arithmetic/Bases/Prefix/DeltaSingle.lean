import Arithmetic.Bases.Prefix.DeltaWords
import Arithmetic.Bases.Prefix.DeltaFour
import Mathlib.Data.Finite.Perm

/-! The single-cycle theorem. There are more permutations than potential
    common obstructions, except for the elementary two-cycle. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {R : Rank α} {B X Y : Set α} {σ : α → α}

lemma Finish.empty (hB : R.Base B) (hX : R.Base X) (hY : R.Base Y) (he : B = ∅) :
    Finish R B σ X Y := by
  have hr := R.base_ncard hB
  rw [he,ncard_empty] at hr
  have hx : X = ∅ := (ncard_eq_zero).mp ((R.base_ncard hX).trans hr.symm)
  have hy : Y = ∅ := (ncard_eq_zero).mp ((R.base_ncard hY).trans hr.symm)
  subst B X Y
  exact ⟨id,id,bijOn_id _,bijOn_id _,by simp⟩

namespace Orbit
variable (O : Orbit R B σ)
include O

/-- The case of at least three positions. -/
theorem finish_large [Nonempty α] (hX : R.Base X) (hY : R.Base Y) (hn : 3 ≤ B.ncard) :
    Finish R B σ X Y := by
  classical
  by_contra hno
  have hf := O.full hX hY hno
  obtain ⟨x,hx,_⟩ := R.match_support O.base hX
  let f (p : Equiv.Perm B) (i : α) := if hi : i ∈ B then x (p ⟨i,hi⟩).val else x i
  have hm (p : Equiv.Perm B) : Matched R B X (f p) := by
    apply hf.matched
    apply bijOn_of_inj ((R.base_ncard O.base).trans (R.base_ncard hX).symm)
    · intro i hi
      simp only [f,dif_pos hi]
      exact hx.mapsTo (p ⟨i,hi⟩).property
    · intro i hi j hj he
      simp only [f,dif_pos hi,dif_pos hj] at he
      have hh := hx.injOn (p ⟨i,hi⟩).property (p ⟨j,hj⟩).property he
      exact congrArg Subtype.val (p.injective (Subtype.ext hh))
  choose g hg hb using fun p ↦ O.blocker hY hno (hm p)
  let w (p : Equiv.Perm B) : Y := ⟨g p,hg p⟩
  have hw : Injective w := by
    intro p q he
    have he' : g p = g q := congrArg Subtype.val he
    apply Equiv.ext
    rintro ⟨i,hi⟩
    have hh := (O.same_direction (hm p) (hb p) (hY.nonloop (hg p)) hi).trans
      ((congrArg (fun z ↦ R.cl (half B σ i z)) he').trans
        (O.same_direction (hm q) (hb q) (hY.nonloop (hg q)) hi).symm)
    have he'' := O.separates hX hY hno hi ((hm p).1.mapsTo hi) ((hm q).1.mapsTo hi) hh
    simp only [f,dif_pos hi] at he''
    exact Subtype.ext (hx.injOn (p ⟨i,hi⟩).property (q ⟨i,hi⟩).property he'')
  have hc := Nat.card_le_card_of_injective w hw
  rw [Nat.card_perm,Nat.card_coe_set_eq,Nat.card_coe_set_eq,
    R.base_ncard hY,← R.base_ncard O.base] at hc
  exact (Nat.lt_factorial_self hn).not_ge hc

lemma finish_two (hX : R.Base X) (hY : R.Base Y) (hn : B.ncard = 2) :
    Finish R B σ X Y := by
  classical
  have hr := (R.base_ncard O.base).symm.trans hn
  obtain ⟨i,j,hij,hij'⟩ := ncard_eq_two.mp hn
  obtain ⟨a,b,u,v,hx,hy,hab,huv,ha,hb⟩ := R.paired_of_bases hr hX hY
  let pick (s t k : α) := if k = i then s else t
  have hp (s t : α) (hne : s ≠ t) : BijOn (pick s t) B {s,t} := by
    rw [hij']
    have he : pick s t '' {i,j} = {s,t} := by simp [image_pair,pick,hij.symm]
    rw [← he]
    apply InjOn.bijOn_image
    intro k hk l hl
    simp only [mem_insert_iff,mem_singleton_iff] at hk hl
    rcases hk with rfl | rfl <;> rcases hl with rfl | rfl <;> simp [pick,hne,hne.symm,hij.symm]
  refine ⟨pick a b,pick u v,by rw [hx]; exact hp _ _ hab,by rw [hy]; exact hp _ _ huv,?_⟩
  intro k hk
  have hc : R {pick a b k,pick u v k} = R univ := by
    by_cases he : k = i
    · simpa [pick,he,hr] using ha
    · simpa [pick,he,hr] using hb
  exact (R.max _).antisymm (hc.ge.trans (R.mono subset_union_right))

/-- A cycle of omitted pairs can be completed by any two prescribed bases. -/
theorem complete (hX : R.Base X) (hY : R.Base Y) : Finish R B σ X Y := by
  rcases B.eq_empty_or_nonempty with he | h
  · exact Finish.empty O.base hX hY he
  letI := h.to_type
  obtain ⟨i,hi⟩ := h
  have hn : 1 < B.ncard := (one_lt_ncard).mpr ⟨i,hi,σ i,O.head hi,(O.moved i hi).symm⟩
  by_cases he : B.ncard = 2
  · exact O.finish_two hX hY he
  exact O.finish_large hX hY (by omega)

end Orbit
end Rota.Delta
