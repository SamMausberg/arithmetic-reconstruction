import Arithmetic.Bases.Triangles.RotaTriangleDef
import Mathlib.Combinatorics.Hall.Finite

/-!
# Matching the neighbourhoods of a vertex

In a balanced-degree graph a vertex can be peeled by matching its two
neighbourhoods. The sufficient condition below uses only a bound on the
number of missing neighbours of the opposite vertices.
-/
noncomputable section
open scoped Classical
namespace Rota.Triangle
open Finset

variable {A B C X Y : Type*} [Fintype A] [Fintype B] [Fintype C]
    [Fintype X] [Fintype Y] {d : ℕ}

lemma card_set (S : Set X) : Fintype.card S = S.ncard := by
  rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]

lemma count_missing (P : X → Prop) : {x | P x}.ncard + {x | ¬ P x}.ncard = Fintype.card X :=
  (Set.ncard_add_ncard_compl {x | P x}).trans Nat.card_eq_fintype_card

lemma dense_matching (P : X → Y → Prop) (he : Fintype.card X = Fintype.card Y)
    (hx : ∀ x, {y | ¬ P x y}.ncard ≤ d) (hy : ∀ y, {x | ¬ P x y}.ncard ≤ d)
    (hd : 2*d ≤ Fintype.card X) :
    ∃ e : X ≃ Y, ∀ x, P x (e x) := by
  let V (x : X) := {y | P x y}.toFinset
  have h (S : Finset X) : S.card ≤ (S.biUnion V).card := by
    by_cases hs : S.card ≤ d
    · by_cases he' : S.Nonempty
      · obtain ⟨x,hx'⟩ := he'
        have hv : (V x).card ≤ (S.biUnion V).card :=
          card_le_card (subset_biUnion_of_mem V hx')
        change ({y | P x y}.toFinset).card ≤ _ at hv
        rw [← Set.ncard_eq_toFinset_card'] at hv
        have hm := count_missing (P x)
        have hh := hx x
        omega
      · simp [not_nonempty_iff_eq_empty.mp he']
    · have hu : S.biUnion V = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hn
        have hsub : (S : Set X) ⊆ {x | ¬ P x y} := by
          intro x hxs hp
          exact hn (mem_biUnion.mpr ⟨x,hxs,Set.mem_toFinset.mpr hp⟩)
        have ht := (Set.ncard_le_ncard hsub).trans (hy y)
        rw [Set.ncard_coe_finset] at ht
        exact hs ht
      rw [hu,card_univ,← he]
      exact card_le_univ _
  obtain ⟨f,hf,hv⟩ := (all_card_le_biUnion_card_iff_existsInjective' V).mp h
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,he⟩),
    fun x ↦ Set.mem_toFinset.mp (hv x)⟩

namespace Graph

structure MatchAt (G : Graph A B C) (a : A) (T : B → C → Prop) : Prop where
  edges : ∀ b c, T b c → G.ab a b ∧ G.bc b c ∧ G.ca c a
  row : ∀ b, G.ab a b → ∃! c, T b c
  col : ∀ c, G.ca c a → ∃! b, T b c

variable {G : Graph A B C}

omit [Fintype A] [Fintype B] [Fintype C] in
lemma from_equiv {a : A}
    (e : {b | G.ab a b} ≃ {c | G.ca c a})
    (he : ∀ b, G.bc b.val (e b).val) : ∃ T, G.MatchAt a T := by
  let T (b : B) (c : C) := ∃ h : G.ab a b, (e ⟨b,h⟩).val = c
  refine ⟨T,?_,?_,?_⟩
  · rintro b _ ⟨h,rfl⟩
    exact ⟨h,he ⟨b,h⟩,(e ⟨b,h⟩).property⟩
  · intro b hb
    exact ⟨(e ⟨b,hb⟩).val,⟨hb,rfl⟩,fun c ⟨_,h⟩ ↦ h.symm⟩
  · intro c hc
    let y : {c | G.ca c a} := ⟨c,hc⟩
    refine ⟨(e.symm y).val,⟨(e.symm y).property,congrArg Subtype.val (e.apply_symm_apply y)⟩,?_⟩
    rintro b ⟨hb,h⟩
    exact congrArg Subtype.val (e.injective
      ((show e ⟨b,hb⟩ = y from Subtype.ext h).trans (e.apply_symm_apply y).symm))

omit [Fintype A] in
lemma match_at (h : G.Balanced) {m : ℕ} (hn : G.Dense m d)
    (hb : Fintype.card B ≤ m) (hc : Fintype.card C ≤ m) (hd : 3*d ≤ m) (a : A) :
    ∃ T, G.MatchAt a T := by
  let X := {b | G.ab a b}
  let Y := {c | G.ca c a}
  have he : Fintype.card X = Fintype.card Y := by
    rw [card_set,card_set]
    exact h.a _
  have hu : 2*d ≤ Fintype.card X := by
    rw [card_set]
    change 2*d ≤ G.da a
    have := hn.a a
    omega
  have hx (b : X) : {c : Y | ¬ G.bc b.val c.val}.ncard ≤ d := by
    apply le_trans (Set.ncard_le_ncard_of_injOn (t := {c | ¬ G.bc b.val c})
      Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn)
    have hm := count_missing (G.bc b.val)
    change G.db b.val + _ = _ at hm
    have := hn.b b.val
    omega
  have hy (c : Y) : {b : X | ¬ G.bc b.val c.val}.ncard ≤ d := by
    apply le_trans (Set.ncard_le_ncard_of_injOn (t := {b | ¬ G.bc b c.val})
      Subtype.val (fun _ h ↦ h) Subtype.val_injective.injOn)
    have hm := count_missing (fun b ↦ G.bc b c.val)
    rw [← h.c] at hm
    have := hn.c c.val
    omega
  obtain ⟨e,he⟩ := dense_matching (fun (b : X) (c : Y) ↦ G.bc b.val c.val) he hx hy hu
  exact from_equiv e he

end Graph
end Rota.Triangle
