import Arithmetic.Bases.Prefix.DeltaGalvinKernel

/-! Galvin's list-edge-coloring bound, in the regular case with row lists. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Galvin

variable {E A B : Type*} [Finite E] {d : ℕ}
    {l : E → A} {r : E → B} {c : E → Fin d} {P W K U : Set E} {e f : E}
variable {α : Type*}

def outgoing (l : E → A) (r : E → B) (c : E → Fin d) (U : Set E) (e : E) :=
  {f ∈ U | Prefer l r c e f}

lemma stable.remove {L : E → Set α} {x : α}
    (h : stable l r c {e ∈ U | x ∈ L e} K)
    (hb : ∀ e ∈ U, (outgoing l r c U e).ncard < (L e).ncard)
    (e : E) (he : e ∈ U \ K) :
    (outgoing l r c (U \ K) e).ncard < (L e \ {x}).ncard := by
  have hh := hb _ he.1
  have hs : outgoing l r c (U \ K) e ⊆ outgoing l r c U e := fun _ hf ↦ ⟨hf.1.1,hf.2⟩
  by_cases hx : x ∈ L e
  · obtain ⟨f,hf,ht⟩ := h.2.2 e ⟨⟨he.1,hx⟩,he.2⟩
    have hn := ncard_lt_ncard ((ssubset_iff_of_subset hs).mpr
      ⟨f,⟨(h.1 hf).1,ht⟩,fun h ↦ h.1.2 hf⟩)
    rw [ncard_diff_singleton_of_mem hx]
    omega
  rw [diff_singleton_eq_self hx]
  exact (ncard_le_ncard hs).trans_lt hh

omit [Finite E] in
lemma add_color {L : E → Set α} {x : α} {g : E → α}
    (h : stable l r c {e ∈ U | x ∈ L e} K)
    (hg : ∀ e ∈ U \ K, g e ∈ L e \ {x})
    (hi : ∀ e ∈ U \ K, ∀ f ∈ U \ K, Conflict l r e f → g e = g f → e = f) :
    ∃ p : E → α, (∀ e ∈ U, p e ∈ L e) ∧
      ∀ e ∈ U, ∀ f ∈ U, Conflict l r e f → p e = p f → e = f := by
  refine ⟨fun e ↦ if e ∈ K then x else g e,?_,?_⟩
  · intro e he
    dsimp only
    by_cases hk : e ∈ K
    · rw [if_pos hk]
      exact (h.1 hk).2
    rw [if_neg hk]
    exact (hg _ ⟨he,hk⟩).1
  intro e he f hf hc hq
  by_cases hk : e ∈ K <;> by_cases hl : f ∈ K <;> simp only [hk,hl,if_true,if_false] at hq
  · exact h.2.1 _ hk _ hl hc
  · exact ((hg _ ⟨hf,hl⟩).2 hq.symm).elim
  · exact ((hg _ ⟨he,hk⟩).2 hq).elim
  exact hi _ ⟨he,hk⟩ _ ⟨hf,hl⟩ hc hq

lemma Reference.paint [Nonempty α] (h : Reference l r c)
    (U : Set E) (L : E → Set α)
    (hb : ∀ e ∈ U, (outgoing l r c U e).ncard < (L e).ncard)
    (m : ℕ) (hm : U.ncard ≤ m) :
    ∃ p : E → α, (∀ e ∈ U, p e ∈ L e) ∧
      ∀ e ∈ U, ∀ f ∈ U, Conflict l r e f → p e = p f → e = f := by
  induction m generalizing U L with
  | zero =>
    have he : U = ∅ := (ncard_eq_zero (Set.toFinite _)).mp (by omega)
    exact ⟨fun _ ↦ Classical.arbitrary α,by simp [he],by simp [he]⟩
  | succ m ih =>
    by_cases hu : U.Nonempty
    · obtain ⟨e,he⟩ := hu
      obtain ⟨x,hx⟩ := nonempty_of_ncard_ne_zero
        ((Nat.zero_le _).trans_lt (hb _ he)).ne'
      obtain ⟨K,hK⟩ := h.kernel {f ∈ U | x ∈ L f}
      have hn : K.Nonempty := by
        by_cases hk : e ∈ K
        · exact ⟨e,hk⟩
        obtain ⟨f,hf,_⟩ := hK.2.2 e ⟨⟨he,hx⟩,hk⟩
        exact ⟨f,hf⟩
      obtain ⟨f,hf⟩ := hn
      have hh := ncard_lt_ncard ((ssubset_iff_of_subset (diff_subset (s:=U) (t:=K))).mpr
        ⟨f,(hK.1 hf).1,fun h ↦ h.2 hf⟩)
      obtain ⟨g,hg,hi⟩ := ih (U \ K) (fun e ↦ L e \ {x}) (hK.remove hb) (by omega)
      exact add_color hK hg hi
    have he := not_nonempty_iff_eq_empty.mp hu
    exact ⟨fun _ ↦ Classical.arbitrary α,by simp [he],by simp [he]⟩

variable [Finite A] [Finite B]

theorem color (l : E → A) (r : E → B) (L : A → Set α)
    (hd : 0 < d) (hl : ∀ a, {e | l e = a}.ncard = d)
    (hr : ∀ b, {e | r e = b}.ncard = d) (hL : ∀ a, (L a).ncard = d) :
    ∃ p : E → α, (∀ a, BijOn p {e | l e = a} (L a)) ∧
      ∀ b, InjOn p {e | r e = b} := by
  obtain ⟨c,hc,hc'⟩ := Rota.Regular.edge_color hl hr
  have h : Reference l r c :=
    ⟨fun e _ he hh ↦ (hc (l e)).injOn rfl he.symm hh,
      fun e _ he hh ↦ (hc' (r e)).injOn rfl he.symm hh⟩
  have hs (a : A) : (L a).ncard ≠ 0 := (hL a).trans_ne hd.ne'
  by_cases hn : Nonempty A
  · obtain ⟨a⟩ := hn
    letI : Nonempty α := ⟨(nonempty_of_ncard_ne_zero (hs a)).choose⟩
    have hb (e : E) (_ : e ∈ (univ : Set E)) :
        (outgoing l r c univ e).ncard < (L (l e)).ncard :=
      (ncard_le_ncard (show outgoing l r c univ e ⊆ {f | Prefer l r c e f}
        from fun _ hf ↦ hf.2)).trans_lt ((h.bound e).trans_eq (hL _).symm)
    obtain ⟨p,hp,hi⟩ := h.paint _ _ hb _ le_rfl
    refine ⟨p,?_,fun _ _ he _ hf he' ↦
      hi _ (mem_univ _) _ (mem_univ _) (.inr (he.trans hf.symm)) he'⟩
    intro b
    have hj : InjOn p {e | l e = b} :=
      fun _ he _ hf he' ↦ hi _ (mem_univ _) _ (mem_univ _) (.inl (he.trans hf.symm)) he'
    have hm : MapsTo p {e | l e = b} (L b) := by
      intro e he
      rw [← show l e = b from he]
      exact hp _ (mem_univ _)
    have he := eq_of_subset_of_ncard_le hm.image_subset
      (by rw [ncard_image_of_injOn hj,hl,hL]) (finite_of_ncard_ne_zero (hs _))
    exact he ▸ hj.bijOn_image
  letI : IsEmpty A := not_nonempty_iff.mp hn
  exact ⟨fun e ↦ isEmptyElim (l e),fun a ↦ isEmptyElim a,fun _ e ↦ isEmptyElim (l e)⟩

end Rota.Delta.Galvin
