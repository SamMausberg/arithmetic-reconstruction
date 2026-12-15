import Arithmetic.Bases.Types.RotaHomFill
import Mathlib.Order.Interval.Finset.Nat

/-!
# A finite selection theorem with a partially ordered family of witnesses

The forward map carries a flag to safe sets avoiding its smallest witness.
The backward map conically extends across the hull of each safe set.
Their composition cannot fix a nonempty flag.
-/

noncomputable section
namespace Rota.Hall
open scoped Classical
variable {α β γ : Type*}

variable [PartialOrder β]

/-- Witnesses have strictly increasing integer levels and a least member.
The hull need only be monotone and contain its generators. -/
structure Test (α β : Type*) [PartialOrder β] where
  base : β
  least : ∀ b, base ≤ b
  level : β → ℕ
  strict : StrictMono level
  contains : β → α → Prop
  hull : Finset α → β
  grows : ∀ ⦃s t⦄, s ⊆ t → hull s ≤ hull t
  includes : ∀ s, ∀ x ∈ s, contains (hull s) x
  mono : ∀ ⦃a b⦄, a ≤ b → ∀ x, contains a x → contains b x

namespace Test

variable {D : Test α β} {R : α → α → Prop} {d r : ℕ}

def Flag (D : Test α β) (r : ℕ) (s : Finset β) : Prop :=
  (∀ a ∈ s, D.level a < r) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≤ b ∨ b ≤ a

def Avoid (D : Test α β) (R : α → α → Prop) (s : Finset β) (t : Finset α) : Prop :=
  Safe R t ∧ ∀ a, (∀ b ∈ s, a ≤ b) → ∀ x ∈ t, ¬ D.contains a x

def Return (D : Test α β) (r : ℕ) (t : Finset α) (s : Finset β) : Prop :=
  D.Flag r s ∧ ∀ a ∈ s, a ≤ D.hull t ∧ ∃ x ∈ t, D.contains a x

lemma Flag.down {s t : Finset β} (hs : D.Flag r s) (ht : t ⊆ s) : D.Flag r t :=
  ⟨fun _ ha => hs.1 _ (ht ha),fun _ ha _ hb => hs.2 _ (ht ha) _ (ht hb)⟩

lemma Flag.least {s : Finset β} (hs : D.Flag r s) (hne : s.Nonempty) :
    ∃ a ∈ s, (∀ b ∈ s, a ≤ b) ∧ s.card ≤ r-D.level a := by
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image D.level hne
  have h (x y : β) (hx : x ∈ s) (hy : y ∈ s) (he : D.level x ≤ D.level y) : x ≤ y := by
    rcases hs.2 _ hx _ hy with h|h
    · exact h
    by_contra hn
    exact he.not_gt (D.strict (lt_of_le_not_ge h hn))
  refine ⟨a,ha,fun b hb => h a b ha hb (hmin b hb),?_⟩
  rw [← Nat.card_Ico]
  exact Finset.card_le_card_of_injOn D.level
    (fun b hb => Finset.mem_Ico.mpr ⟨hmin b hb,hs.1 _ hb⟩)
    (fun x hx y hy he => le_antisymm (h x y hx hy he.le) (h y x hy hx he.ge))

lemma Flag.add_base {s : Finset β} (hs : D.Flag r s) (h : D.level D.base < r) :
    D.Flag r (insert D.base s) := by
  constructor
  · intro b hb
    rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact h
    · exact hs.1 b hb'
  · intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl|ha'
    · exact Or.inl (D.least _)
    rcases Finset.mem_insert.mp hb with rfl|hb'
    · exact Or.inr (D.least _)
    exact hs.2 _ ha' _ hb'

variable [Fintype α] [Fintype β]

def Enough (D : Test α β) (R : α → α → Prop) (d r : ℕ) : Prop :=
  ∀ a, D.level a < r → Room R d (r - D.level a - 1)
    (Finset.univ.filter (fun x => ¬ D.contains a x))

private lemma forward (ref : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (h : D.Enough R d r) : ∃ F, Carried (D.Flag r) (D.Avoid R) F := by
  apply build
  · simp [Flag]
  · exact fun _ _ ht hs => hs.down ht
  · simp [Avoid,Safe]
  · exact fun _ _ _ hst hu =>
      ⟨hu.1,fun a ha => hu.2 a (fun b hb => ha b (hst hb))⟩
  intro s hs hn z hz hu
  obtain ⟨a,ha,hmin,hcard⟩ := hs.least hn
  let U := Finset.univ.filter (fun x => ¬ D.contains a x)
  let k := s.card-1
  have hk : k+1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hn)
  have hh : Room R d k U := by
    obtain ⟨B,hb,hsize,hR,hdeg⟩ := h a (hs.1 a ha)
    exact ⟨B,hb,lt_of_le_of_lt (Nat.mul_le_mul_right d (by omega)) hsize,hR,hdeg⟩
  have hsup : Supported R U k z := by
    intro t ht
    obtain ⟨hc,hr,he⟩ := hu t ht
    exact ⟨by omega,fun _ hx => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,he a hmin _ hx⟩,hr⟩
  obtain ⟨w,hw,hs'⟩ := matching_fill ref sym hh hsup hz
  refine ⟨w,hw,?_⟩
  intro t ht
  obtain ⟨hc,hsub,hr⟩ := hs' _ ht
  refine ⟨hc.trans hk,hr,?_⟩
  intro b hb x hx hc'
  exact (Finset.mem_filter.mp (hsub hx)).2 (D.mono (hb a ha) _ hc')

private lemma backward (bad : ∀ t, Safe R t → D.level (D.hull t) < r) :
    ∃ G, Carried (Safe R) (D.Return r) G := by
  apply build
  · simp [Safe]
  · exact fun _ _ ht hs => hs.subset ht
  · simp [Return,Flag]
  · intro t u s htu h
    refine ⟨h.1,?_⟩
    intro a ha
    obtain ⟨hl,x,hx,hc⟩ := h.2 a ha
    exact ⟨hl.trans (D.grows htu),x,htu hx,hc⟩
  intro t ht hn v hv hs
  let a := D.hull t
  refine ⟨cone a v, by rw [bd_cone,hv,cone_zero,add_zero],?_⟩
  intro s h
  obtain ⟨ha,hv'⟩ := cone_mem h
  obtain ⟨hc,hf,hcarr⟩ := hs _ hv'
  refine ⟨(Finset.card_erase_add_one ha).symm.trans hc,?_,?_⟩
  · constructor
    · intro b hb
      by_cases he : b = a
      · subst b; exact bad _ ht
      exact hf.1 _ (Finset.mem_erase.mpr ⟨he,hb⟩)
    · intro b hb c hc
      by_cases h1 : b = a
      · subst b
        by_cases h2 : c = a
        · exact Or.inr h2.le
        exact Or.inr (hcarr _ (Finset.mem_erase.mpr ⟨h2,hc⟩)).1
      have hb' := Finset.mem_erase.mpr ⟨h1,hb⟩
      by_cases h2 : c = a
      · subst c; exact Or.inl (hcarr _ hb').1
      exact hf.2 _ hb' _ (Finset.mem_erase.mpr ⟨h2,hc⟩)
  · intro b hb
    by_cases he : b = a
    · subst b
      obtain ⟨x,hx⟩ := hn
      exact ⟨le_rfl,x,hx,D.includes t x hx⟩
    exact hcarr _ (Finset.mem_erase.mpr ⟨he,hb⟩)

/-- A safe selection whose hull has level at least the prescribed target. -/
theorem select (D : Test α β) (ref : ∀ x, R x x) (sym : ∀ x y, R x y → R y x)
    (h : D.Enough R d r) : ∃ t, Safe R t ∧ r ≤ D.level (D.hull t) := by
  by_contra hn
  have bad (t : Finset α) (ht : Safe R t) : D.level (D.hull t) < r :=
    lt_of_not_ge (fun e => hn ⟨t,ht,e⟩)
  have hb := lt_of_le_of_lt (D.strict.monotone (D.least _)) (bad ∅ (by simp [Safe]))
  obtain ⟨F,hF⟩ := forward ref sym h
  obtain ⟨G,hG⟩ := backward bad
  let H (s : Finset β) := act G (F s)
  apply trace_obstruction (A := D.Flag r) D.base (fun _ hs => hs.add_base hb) H
  · simp [H,hF.empty,hG.empty]
  · intro s hs; simp [H,hF.invalid s hs]
  · intro s hs
    change bd (act G (F s)) = act H (bd (atom s))
    rw [chain_act G (F s) (fun t ht => hG.commute t (hF.support _ _ ht).1),
      hF.commute s hs,act_comp]
  · intro s t ht
    obtain ⟨u,-,hu⟩ := act_eval ht
    exact (hG.support u t hu).1
  · intro s hs
    by_contra hdiag
    obtain ⟨u,hu,hg⟩ := act_eval hdiag
    obtain ⟨hf,hret⟩ := hG.support u s hg
    obtain ⟨a,ha,hmin,-⟩ := hf.least (Finset.nonempty_iff_ne_empty.mpr hs)
    obtain ⟨-,x,hx,hc⟩ := hret _ ha
    exact (hF.support s u hu).2 a hmin x hx hc

end Test
end Rota.Hall
