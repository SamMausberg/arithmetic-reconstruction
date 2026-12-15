import Arithmetic.Bases.Prefix.DeltaDense
import Mathlib.Tactic.IntervalCases

/-! Schedules with five or six prescribed consecutive entries. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α : Type*} [Finite α] {B A D : Set α} {n : ℕ} [NeZero n]
  {a b c d e w : α}

lemma order_start (hn : B.ncard = n) (m : ℕ) (hm : m ≤ n) (v : ℕ → α)
    (hv : ∀ i < m, v i ∈ B) (hi : ∀ i < m, ∀ j < i, v j ≠ v i) :
    ∃ t : ZMod n → α, BijOn t univ B ∧ ∀ i < m, t i = v i := by
  classical
  induction m with
  | zero =>
    obtain ⟨e⟩ := (Finite.card_eq (α := ZMod n) (β := B)).mp
      (by rw [Nat.card_coe_set_eq,hn,Nat.card_zmod])
    refine ⟨Subtype.val ∘ e,⟨fun _ _ ↦ (e _).property,?_,?_⟩,by simp⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
    · intro x hx
      refine ⟨e.symm ⟨x,hx⟩,mem_univ _,?_⟩
      simp
  | succ m ih =>
    obtain ⟨t,ht,htv⟩ := ih (by omega) (fun i h ↦ hv i (by omega))
      (fun i h ↦ hi i (by omega))
    have hperm := Equiv.swap_bijOn_self
      (iff_of_true (ht.mapsTo (mem_univ (m : ZMod n))) (hv m (by omega)))
    refine ⟨Equiv.swap (t m) (v m) ∘ t,hperm.comp ht,?_⟩
    intro i him
    rcases (Nat.lt_succ_iff.mp him).eq_or_lt with h | h
    · subst i; exact Equiv.swap_apply_left _ _
    have hne : t i ≠ t m :=
      fun he ↦ zmod_cast_ne (show i < n by omega) (show m < n by omega) h.ne
        (ht.injOn (mem_univ _) (mem_univ _) he)
    have hne' : t i ≠ v m := by rw [htv _ h]; exact hi _ (by omega) i h
    rw [comp_apply,Equiv.swap_apply_of_ne_of_ne hne hne',htv _ h]

lemma order_five (hn : B.ncard = n) (hs : 5 ≤ n) (hu : A ∪ D = B)
    (hd : Disjoint A D) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd' : d ∈ D) (he : e ∈ D) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hde : d ≠ e) :
    ∃ t : ZMod n → α, BijOn t univ B ∧ t 0 = a ∧ t 1 = b ∧ t 2 = c ∧
      t 3 = d ∧ t 4 = e := by
  let v (i : ℕ) := if i=0 then a else if i=1 then b else if i=2 then c else if i=3 then d else e
  have hv : ∀ i < 5, v i ∈ B := by
    intro i hi
    rw [← hu]
    interval_cases i <;> simp [v,ha,hb,hc,hd',he]
  have hj : ∀ i < 5, ∀ j < i, v j ≠ v i := by
    have hx (r s : α) (hr : r ∈ A) (hs : s ∈ D) : r ≠ s :=
      fun h ↦ disjoint_left.mp hd hr (h ▸ hs)
    intro i hi j hj
    interval_cases i <;> interval_cases j <;>
      simp [v,hab,hac,hbc,hde,hx _ _ ha hd',hx _ _ hb hd',hx _ _ hc hd',
        hx _ _ ha he,hx _ _ hb he,hx _ _ hc he]
  obtain ⟨t,ht,htv⟩ := order_start hn 5 hs v hv hj
  exact ⟨t,ht,by simpa [v] using htv 0 (by decide),by simpa [v] using htv 1 (by decide),
    by simpa [v] using htv 2 (by decide),by simpa [v] using htv 3 (by decide),
    by simpa [v] using htv 4 (by decide)⟩

lemma order_six (hn : B.ncard = n) (hs : 6 ≤ n) (hu : A ∪ D = B)
    (hd : Disjoint A D) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd' : d ∈ D) (he : e ∈ D) (hw : w ∈ D) (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hde : d ≠ e) (hdw : d ≠ w) (hew : e ≠ w) :
    ∃ t : ZMod n → α, BijOn t univ B ∧ t 0 = a ∧ t 1 = b ∧ t 2 = c ∧
      t 3 = d ∧ t 4 = e ∧ t 5 = w := by
  classical
  obtain ⟨t,ht,h₀,h₁,h₂,h₃,h₄⟩ := order_five hn (by omega) hu hd ha hb hc hd' he hab hac hbc hde
  have hw' : w ∈ B := hu.subset (Or.inr hw)
  have hh := Equiv.swap_bijOn_self (iff_of_true (ht.mapsTo (mem_univ (5 : ZMod n))) hw')
  let s := Equiv.swap (t 5) w ∘ t
  have active (i : ℕ) (hi : i < 5) : t i ≠ t 5 := by
    have hne := zmod_cast_ne (show i < n by omega) (show 5 < n by omega) hi.ne
    rw [Nat.cast_ofNat] at hne
    exact fun h ↦ hne (ht.injOn (mem_univ _) (mem_univ _) h)
  have fixed (i : ZMod n) (x : α) (hi : t i = x) (hne : t i ≠ t 5) (hw : x ≠ w) : s i = x := by
    have hne' : t i ≠ w := hi.symm ▸ hw
    exact (Equiv.swap_apply_of_ne_of_ne hne hne').trans hi
  have hu' (x : α) (hx : x ∈ A) : x ≠ w := fun h ↦ disjoint_left.mp hd hx (h ▸ hw)
  exact ⟨s,hh.comp ht,fixed _ _ h₀ (by simpa using active 0 (by decide)) (hu' _ ha),
    fixed _ _ h₁ (by simpa using active 1 (by decide)) (hu' _ hb),
    fixed _ _ h₂ (by simpa using active 2 (by decide)) (hu' _ hc),
    fixed _ _ h₃ (by simpa using active 3 (by decide)) hdw,
    fixed _ _ h₄ (by simpa using active 4 (by decide)) hew,
    Equiv.swap_apply_left _ _⟩

end Rota.Delta
