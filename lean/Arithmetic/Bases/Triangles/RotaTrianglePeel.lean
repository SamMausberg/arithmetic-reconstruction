import Arithmetic.Bases.Triangles.RotaTriangleMatch

/-! # Removing a vertex and restoring its matched triangles -/
noncomputable section
open scoped Classical
namespace Rota.Triangle

lemma unique_count {X : Type*} {P : X → Prop} {D : Prop}
    (hd : ∀ x, P x → D) (h : D → ∃! x, P x) :
    {x | P x}.ncard = if D then 1 else 0 := by
  by_cases he : D
  · rw [if_pos he,Set.ncard_eq_one]
    obtain ⟨x,hx,hu⟩ := h he
    refine ⟨x,?_⟩
    ext y
    exact ⟨hu y,fun e ↦ (show y = x from e).symm ▸ hx⟩
  · have hem : {x | P x} = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ he (hd x hx)
    simp [hem,he]

lemma remove_count {X : Type*} [Finite X] (P Q : X → Prop)
    (hs : ∀ x, Q x → P x) {D : Prop} (hd : ∀ x, Q x → D) (h : D → ∃! x, Q x) :
    {x | P x ∧ ¬ Q x}.ncard + (if D then 1 else 0) = {x | P x}.ncard := by
  rw [← unique_count hd h]
  exact Set.ncard_diff_add_ncard_of_subset (show {x | Q x} ⊆ {x | P x} from hs)

lemma subtype_loss {X : Type*} [Finite X] (P : X → Prop) (x : X) :
    {z : {z // z ≠ x} | P z.val}.ncard + (if P x then 1 else 0) = {z | P z}.ncard := by
  have he := Set.ncard_subtype (fun z ↦ z ≠ x) {z | P z}
  change {z : {z // z ≠ x} | P z.val}.ncard = ({z | P z} \ {x}).ncard at he
  rw [he]
  by_cases hx : P x
  · rw [if_pos hx]
    exact Set.ncard_diff_singleton_add_one hx
  · rw [if_neg hx,Set.diff_singleton_eq_self (show x ∉ {z | P z} from hx),Nat.add_zero]

lemma card_without {X : Type*} [Fintype X] (x : X) :
    Fintype.card {z // z ≠ x} + 1 = Fintype.card X := by
  have h := subtype_loss (fun _ ↦ True) x
  simpa [Set.ncard_univ,Nat.card_eq_fintype_card] using h

namespace Graph
variable {A B C : Type*} {G : Graph A B C} {a : A} {T : B → C → Prop}

def peel (G : Graph A B C) (a : A) (T : B → C → Prop) : Graph {x // x ≠ a} B C :=
  ⟨fun x b ↦ G.ab x.val b,fun b c ↦ G.bc b c ∧ ¬ T b c,fun c x ↦ G.ca c x.val⟩

lemma restore (h : G.MatchAt a T) (hu : (G.peel a T).Decomp) : G.Decomp := by
  obtain ⟨Q,hQ⟩ := hu
  let P (x : A) (b : B) (c : C) := if hx : x = a then T b c else Q ⟨x,hx⟩ b c
  have hp (b : B) (c : C) : P a b c ↔ T b c := by simp [P]
  have hp' (x : A) (hx : x ≠ a) (b : B) (c : C) : P x b c ↔ Q ⟨x,hx⟩ b c := by
    simp [P,hx]
  refine ⟨P,?_,?_,?_,?_⟩
  · intro x b c hx
    by_cases he : x = a
    · subst x
      exact h.edges b c ((hp b c).mp hx)
    obtain ⟨h₁,h₂,h₃⟩ := hQ.edges _ _ _ ((hp' x he _ _).mp hx)
    exact ⟨h₁,h₂.1,h₃⟩
  · intro x b hab
    by_cases he : x = a
    · subst x
      simpa only [hp] using h.row _ hab
    simpa only [hp' x he] using hQ.ab ⟨x,he⟩ b hab
  · intro b c hbc
    by_cases ht : T b c
    · refine ⟨a,(hp _ _).mpr ht,?_⟩
      intro x hx
      by_contra he
      exact (hQ.edges _ _ _ ((hp' _ he _ _).mp hx)).2.1.2 ht
    obtain ⟨x,hx,huniq⟩ := hQ.bc b c ⟨hbc,ht⟩
    refine ⟨x.val,(hp' _ x.property _ _).mpr hx,?_⟩
    intro y hy
    by_cases he : y = a
    · subst y
      exact (ht ((hp _ _).mp hy)).elim
    exact congrArg Subtype.val (huniq ⟨y,he⟩ ((hp' _ he _ _).mp hy))
  · intro c x hca
    by_cases he : x = a
    · subst x
      simpa only [hp] using h.col _ hca
    simpa only [hp' x he] using hQ.ca c ⟨x,he⟩ hca

variable [Fintype A] [Fintype B] [Fintype C]

omit [Fintype A] [Fintype B] in
lemma MatchAt.degree_b (h : G.MatchAt a T) (b : B) :
    (G.peel a T).db b + (if G.ab a b then 1 else 0) = G.db b :=
  remove_count (G.bc b) (T b) (fun _ ht ↦ (h.edges _ _ ht).2.1)
    (fun _ ht ↦ (h.edges _ _ ht).1) (h.row b)

omit [Fintype A] [Fintype C] in
lemma MatchAt.degree_c (h : G.MatchAt a T) (c : C) :
    {b | (G.peel a T).bc b c}.ncard + (if G.ca c a then 1 else 0) =
      {b | G.bc b c}.ncard :=
  remove_count (fun b ↦ G.bc b c) (fun b ↦ T b c) (fun _ ht ↦ (h.edges _ _ ht).2.1)
    (fun _ ht ↦ (h.edges _ _ ht).2.2) (h.col c)

lemma Balanced.peel (hb : G.Balanced) (h : G.MatchAt a T) : (G.peel a T).Balanced := by
  constructor
  · intro x
    exact hb.a x.val
  · intro b
    exact Nat.add_right_cancel ((h.degree_b b).trans
      ((hb.b b).trans (subtype_loss (fun x ↦ G.ab x b) a).symm))
  · intro c
    exact Nat.add_right_cancel ((subtype_loss (G.ca c) a).trans
      ((hb.c c).trans (h.degree_c c).symm))

omit [Fintype B] in
lemma Dense.peel {m d : ℕ} (hn : G.Dense (m+1) d) (h : G.MatchAt a T) :
    (G.peel a T).Dense m d := by
  constructor
  · intro x
    exact (Nat.le_succ m).trans (hn.a x.val)
  · intro b
    have hx := hn.b b
    have hu := h.degree_b b
    split at hu <;> omega
  · intro c
    have hx := hn.c c
    have hu : (G.peel a T).dc c + (if G.ca c a then 1 else 0) = G.dc c :=
      subtype_loss (G.ca c) a
    split at hu <;> omega

end Graph
end Rota.Triangle
