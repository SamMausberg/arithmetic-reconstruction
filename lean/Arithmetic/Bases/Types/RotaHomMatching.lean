import Arithmetic.Bases.Types.RotaHomPoset
import Arithmetic.Bases.Arrays.RotaRegularMatch
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Disjoint colour slots

A selected occurrence (x,j) consumes both the label x and the slot
(c(x),j). The full compatibility graph has an explicit decomposition
into m matchings when both degrees are at most m.
-/

noncomputable section
namespace Rota.Hall
open scoped Classical
variable {α β γ : Type*}

open Set
variable {ι σ : Type*} {m k : ℕ}

def Clash (a : α → β) (b : α → γ) (x y : α) : Prop := a x = a y ∨ b x = b y

lemma Clash.ref (a : α → β) (b : α → γ) (x : α) : Clash a b x x := Or.inl rfl

lemma Clash.symm (a : α → β) (b : α → γ) (x y : α) :
    Clash a b x y → Clash a b y x := Or.imp Eq.symm Eq.symm

private lemma few {a : α → β} {b : α → γ} {B : Finset α} (h : Safe (Clash a b) B)
    (x : α) : (B.filter (Clash a b x)).card ≤ 2 := by
  let U := B.filter (fun y => a x = a y)
  let V := B.filter (fun y => b x = b y)
  have hu : U.card ≤ 1 := Finset.card_le_one.mpr (by
    intro y hy z hz
    obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz',he'⟩ := Finset.mem_filter.mp hz
    exact h y hy' z hz' (Or.inl (he.symm.trans he')))
  have hv : V.card ≤ 1 := Finset.card_le_one.mpr (by
    intro y hy z hz
    obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
    obtain ⟨hz',he'⟩ := Finset.mem_filter.mp hz
    exact h y hy' z hz' (Or.inr (he.symm.trans he')))
  have hsub : B.filter (Clash a b x) ⊆ U ∪ V := by
    intro y hy
    obtain ⟨hy',he⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_union.mpr (he.imp (fun e => Finset.mem_filter.mpr ⟨hy',e⟩)
      (fun e => Finset.mem_filter.mpr ⟨hy',e⟩))
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le U V)
  omega

lemma room_of_colouring [Fintype α] {a : α → β} {b : α → γ}
    (code : α → Fin m) (proper : ∀ x y, Clash a b x y → code x = code y → x = y)
    (U : Finset α) (h : m*(k*2) < U.card) : Room (Clash a b) 2 k U := by
  have hex : ∃ i, k*2 < (Regular.part (↑U : Set α) code i).ncard := by
    by_contra! hn
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hn i)
    rw [← Regular.count_all, ncard_coe_finset, Finset.sum_const,Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hsum
    omega
  obtain ⟨i,hi⟩ := hex
  let A := Regular.part (↑U : Set α) code i
  have hs : Safe (Clash a b) A.toFinset := by
    intro x hx y hy hr
    exact proper x y hr ((Set.mem_toFinset.mp hx).2.trans (Set.mem_toFinset.mp hy).2.symm)
  exact ⟨A.toFinset,fun _ hx => (Set.mem_toFinset.mp hx).1,
    hi.trans_eq (Set.ncard_eq_toFinset_card' A),hs,few hs⟩

def slot (c : α → σ) (x : α × ι) : σ × ι := (c x.1,x.2)

lemma slot_colouring [Fintype α] [Fintype ι] [NeZero m]
    (c : α → σ) (hi : Fintype.card ι ≤ m) (hc : ∀ u, {x | c x = u}.ncard ≤ m) :
    ∃ code : α × ι → Fin m, ∀ x y, Clash Prod.fst (slot c) x y → code x = code y → x = y := by
  have he (u : σ) : Nonempty (↥{x | c x = u} ↪ Fin m) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    exact hc u
  let g (u : σ) := Classical.choice (he u)
  let a (x : α) := g (c x) ⟨x,rfl⟩
  have hinj (x y : α) (h : c x = c y) (ha : a x = a y) : x = y := by
    have f (u : σ) (z : α) (hz : c z = u) : a z = g u ⟨z,hz⟩ := by subst u; rfl
    rw [f (c y) x h, f (c y) y rfl] at ha
    exact congrArg Subtype.val ((g _).injective ha)
  obtain ⟨d⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ι ≤ Fintype.card (Fin m) by rwa [Fintype.card_fin])
  refine ⟨fun x => a x.1 + d x.2,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ (h|h) eq
  · change x = y at h
    subst y
    exact Prod.ext rfl (d.injective (add_left_cancel eq))
  · obtain ⟨h1,h2⟩ := Prod.mk.inj (show (c x,i) = (c y,j) from h)
    subst j
    exact Prod.ext (hinj x y h1 (add_right_cancel eq)) rfl

end Rota.Hall
