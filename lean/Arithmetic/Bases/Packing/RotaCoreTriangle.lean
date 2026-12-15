import Arithmetic.Bases.Triangles.RotaTriangleBalance

/-! Removing isolated rows before invoking dense triangle decomposition. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Triangle Set
variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {G : Graph A B C} {O : Set A} {n t : ℕ}

def trim (G : Graph A B C) (O : Set A) : Graph O B C :=
  ⟨fun a b ↦ G.ab a b,G.bc,fun c a ↦ G.ca c a⟩

omit [Fintype A] [Fintype B] [Fintype C] in
lemma count_trim (P : A → Prop) (h : ∀ a, P a → a ∈ O) :
    {a : O | P a}.ncard = {a | P a}.ncard := by
  have he : Subtype.val '' {a : O | P a} = {a | P a} := by
    ext a
    exact ⟨fun ⟨x,hx,he⟩ ↦ he ▸ hx, fun ha ↦ ⟨⟨a,h a ha⟩,ha,rfl⟩⟩
  rw [← he,ncard_image_of_injective _ Subtype.val_injective]

omit [Fintype A] [Fintype B] [Fintype C] in
lemma trim_balanced (hb : G.Balanced)
    (h₁ : ∀ a b, G.ab a b → a ∈ O) (h₂ : ∀ c a, G.ca c a → a ∈ O) :
    (trim G O).Balanced :=
  ⟨fun a ↦ hb.a a,fun b ↦ (hb.b b).trans (count_trim (fun a ↦ G.ab a b)
    (fun a ↦ h₁ a b)).symm,fun c ↦ (count_trim (G.ca c) (h₂ c)).trans (hb.c c)⟩

omit [Fintype A] [Fintype B] [Fintype C] in
lemma trim_restore (h₁ : ∀ a b, G.ab a b → a ∈ O) (h₂ : ∀ c a, G.ca c a → a ∈ O)
    (hg : (trim G O).Decomp) : G.Decomp := by
  obtain ⟨Q,hQ⟩ := hg
  let T a b c := ∃ ha : a ∈ O, Q ⟨a,ha⟩ b c
  refine ⟨T,?_,?_,?_,?_⟩
  · rintro a b c ⟨ha,h⟩
    exact hQ.edges _ _ _ h
  · intro a b h
    obtain ⟨c,hc,hu⟩ := hQ.ab ⟨a,h₁ a b h⟩ b h
    exact ⟨c,⟨_,hc⟩,fun c' ⟨_,hc'⟩ ↦ hu c' hc'⟩
  · intro b c h
    obtain ⟨a,ha,hu⟩ := hQ.bc b c h
    exact ⟨a,⟨a.property,ha⟩,fun a' ⟨ha',h'⟩ ↦ congrArg Subtype.val (hu ⟨a',ha'⟩ h')⟩
  · intro c a h
    obtain ⟨b,hb,hu⟩ := hQ.ca c ⟨a,h₂ c a h⟩ h
    exact ⟨b,⟨_,hb⟩,fun b' ⟨_,hb'⟩ ↦ hu b' hb'⟩

theorem dense_trimmed (even : EvenAssertion) (hb : G.Balanced)
    (h₁ : ∀ a b, G.ab a b → a ∈ O) (h₂ : ∀ c a, G.ca c a → a ∈ O)
    (ha : O.ncard ≤ n) (ha' : n ≤ O.ncard+t)
    (hB : Fintype.card B = n) (hC : Fintype.card C ≤ n) (hC' : n ≤ Fintype.card C+t)
    (ht : 0 < t) (hn : 10^18*t ≤ n)
    (da : ∀ a ∈ O, n ≤ G.da a + 5*t) (db : ∀ b, n ≤ G.db b + 5*t)
    (dc : ∀ c, n ≤ G.dc c + 5*t) : G.Decomp := by
  let m := 2*((n-t)/2)
  let k := O.ncard + n + Fintype.card C - 3*m
  have hA : Fintype.card O = O.ncard := by rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hem : Even m := even_two_mul _
  have hm : n-t-1 ≤ m ∧ m ≤ n-t := by unfold m; omega
  have hk : O.ncard + n + Fintype.card C = 3*m+k := by unfold k; omega
  apply trim_restore h₁ h₂
  refine Graph.balance (k := k) (d := 10*t) even hem (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (trim_balanced hb h₁ h₂) ?_
  constructor
  · intro a
    change m+k ≤ G.da a + 10*t
    have := da a a.property
    omega
  · intro b
    change m+k ≤ G.db b + 10*t
    have := db b
    omega
  · intro c
    have he : (trim G O).dc c = G.dc c := count_trim _ (h₂ c)
    rw [he]
    have := dc c
    omega

end Rota.Concentrated
