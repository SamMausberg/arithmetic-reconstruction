import Arithmetic.Bases.Types.RotaHomChain

/-!
# Building carried chain maps and the cone trace obstruction

Everything takes place in finite sums, including the trace computation.
-/

noncomputable section
namespace Rota.Hall
open scoped Classical
variable {α β γ : Type*}

variable [Fintype α] [Fintype β]
variable {A : Finset α → Prop} {P : Finset α → Finset β → Prop}

structure Carried (A : Finset α → Prop) (P : Finset α → Finset β → Prop)
    (F : Finset α → Chain β) : Prop where
  empty : F ∅ = atom ∅
  invalid : ∀ s, ¬ A s → F s = 0
  commute : ∀ s, A s → bd (F s) = act F (bd (atom s))
  support : ∀ s t, F s t ≠ 0 → P s t

def Filling (A : Finset α → Prop) (P : Finset α → Finset β → Prop) : Prop :=
  ∀ s, A s → s.Nonempty → ∀ v : Chain β, bd v = 0 →
    (∀ t, v t ≠ 0 → t.card+1 = s.card ∧ P s t) →
    ∃ w : Chain β, bd w = v ∧ ∀ t, w t ≠ 0 → t.card = s.card ∧ P s t

private lemma build_aux (down : ∀ ⦃s t⦄, s ⊆ t → A t → A s)
    (init : P ∅ ∅) (mono : ∀ ⦃s t u⦄, s ⊆ t → P s u → P t u) (fill : Filling A P)
    (m : ℕ) :
    ∃ F : Finset α → Chain β, F ∅ = atom ∅ ∧ ∀ s, s.card ≤ m → A s →
      bd (F s) = act F (bd (atom s)) ∧
      ∀ t, F s t ≠ 0 → t.card = s.card ∧ P s t := by
  induction m with
  | zero =>
    refine ⟨fun _ => atom ∅,rfl,?_⟩
    intro s hs _
    have he : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    refine ⟨by simp,?_⟩
    intro t ht
    have ht' : t = ∅ := by by_contra h; simp [atom,h] at ht
    subst t
    exact ⟨rfl,init⟩
  | succ m ih =>
    obtain ⟨F,he,hF⟩ := ih
    have step (s : Finset α) (hs : s.card = m+1 ∧ A s) :
        ∃ w : Chain β, bd w = act F (bd (atom s)) ∧
          ∀ t, w t ≠ 0 → t.card = s.card ∧ P s t := by
      have hn : s.Nonempty := Finset.card_pos.mp (by omega)
      apply fill s hs.2 hn
      · rw [chain_act,bd_atom_twice,act_zero]
        intro t ht
        obtain ⟨hst,hc⟩ := bd_smaller ht
        exact (hF t (by omega) (down hst hs.2)).1
      · intro u hu
        obtain ⟨t,ht,hfu⟩ := act_eval hu
        obtain ⟨hst,hc⟩ := bd_smaller ht
        obtain ⟨heq,hp⟩ := (hF t (by omega) (down hst hs.2)).2 u hfu
        exact ⟨by omega,mono hst hp⟩
    let G (s : Finset α) :=
      if hs : s.card = m+1 ∧ A s then (step s hs).choose else F s
    refine ⟨G,by simp [G,he],?_⟩
    intro s hcard hs
    have heq : act G (bd (atom s)) = act F (bd (atom s)) := by
      funext t
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hu : bd (atom s) u = 0
      · simp [hu]
      have hc := (bd_smaller hu).2
      rw [show G u = F u from dif_neg (by omega)]
    rw [heq]
    by_cases h : s.card = m+1 ∧ A s
    · rw [show G s = (step s h).choose from dif_pos h]
      exact (step s h).choose_spec
    · rw [show G s = F s from dif_neg h]
      have hh : s.card ≠ m+1 := fun e => h ⟨e,hs⟩
      exact hF s (by omega) hs

lemma build (empty : A ∅) (down : ∀ ⦃s t⦄, s ⊆ t → A t → A s)
    (init : P ∅ ∅) (mono : ∀ ⦃s t u⦄, s ⊆ t → P s u → P t u) (fill : Filling A P) :
    ∃ F, Carried A P F := by
  obtain ⟨F,he,hF⟩ := build_aux down init mono fill (Fintype.card α)
  let G (s : Finset α) := if A s then F s else 0
  refine ⟨G,by simp [G,empty,he],fun s h => if_neg h,?_,?_⟩
  · intro s hs
    rw [show G s = F s from if_pos hs, (hF s s.card_le_univ hs).1]
    funext t
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases hu : bd (atom s) u = 0
    · simp [hu]
    rw [show G u = F u from if_pos (down (bd_smaller hu).1 hs)]
  · intro s t h
    by_cases hs : A s
    · rw [show G s = F s from if_pos hs] at h
      exact ((hF s s.card_le_univ hs).2 t h).2
    · simp [G,hs] at h

omit [Fintype α] in
lemma cone_mem {x : α} {z : Chain α} {s : Finset α} (h : cone x z s ≠ 0) :
    x ∈ s ∧ z (s.erase x) ≠ 0 := by
  by_cases hx : x ∈ s
  · exact ⟨hx, by simpa [cone,hx] using h⟩
  · simp [cone,hx] at h

lemma trace_obstruction (p : α) (apex : ∀ s, A s → A (insert p s))
    (H : Finset α → Chain α) (he : H ∅ = atom ∅) (hz : ∀ s, ¬ A s → H s = 0)
    (hcomm : ∀ s, A s → bd (H s) = act H (bd (atom s)))
    (hsupp : ∀ s t, H s t ≠ 0 → A t) (hdiag : ∀ s, s ≠ ∅ → H s s = 0) : False := by
  let L (s : Finset α) := cone p (H s)
  have heq (s : Finset α) : act L (bd (atom s)) s = cone p (bd (H s)) s := by
    by_cases ha : A s
    · rw [hcomm s ha,cone_act]
    rw [hz s ha,bd_zero,cone_zero]
    apply act_eq_zero
    intro t _
    by_contra h
    obtain ⟨hp,ht⟩ := cone_mem h
    have hh := apex _ (hsupp _ _ ht)
    rw [Finset.insert_erase hp] at hh
    exact ha hh
  have htrace := trace_bd L
  simp only [heq,L,bd_cone,Pi.add_apply,Finset.sum_add_distrib] at htrace
  have ht : (∑ s, H s s) = 0 := add_right_cancel (htrace.trans (zero_add _).symm)
  rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _) (fun s _ h => hdiag s h),
    he,atom_self] at ht
  exact one_ne_zero ht

end Rota.Hall
