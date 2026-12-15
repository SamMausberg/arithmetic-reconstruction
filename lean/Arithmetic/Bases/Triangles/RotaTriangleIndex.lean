import Arithmetic.Bases.Triangles.RotaTriangleVariance
import Arithmetic.Bases.Triangles.RotaTriangleResidualDef
import Arithmetic.Bases.Triangles.RotaTriangleRef

/-!
# Indexing the three parts to bound the deletion load

Index the first part arbitrarily. The second permutation controls the AB
defects opposite each C vertex, and the third permutation simultaneously
controls the BC and CA defects opposite each A or B vertex.
-/

noncomputable section
namespace Rota.Triangle.Index
open scoped Classical
open Set

variable {Γ : Type*} {n d K : ℕ} {L : Set (Tri Γ)} {G : Graph Γ Γ Γ}

def removed (L : Set (Tri Γ)) (G : Graph Γ Γ Γ) : Set (Tri Γ) :=
  {t ∈ L | ¬ G.ab (t 0) (t 1) ∨ ¬ G.bc (t 1) (t 2) ∨ ¬ G.ca (t 2) (t 0)}

lemma unique (sq : Square L) {t u : Tri Γ} (ht : t ∈ L) (hu : u ∈ L) (i : Fin 3)
    (h : t i = u i) (h' : t (i+1) = u (i+1)) : t = u :=
  (sq i (u i) (u (i+1))).unique ⟨ht,h,h'⟩ ⟨hu,rfl,rfl⟩

def complete (sq : Square L) (i : Fin 3) (x y : Γ) : Tri Γ :=
  (sq i x y).exists.choose

lemma complete_eq (sq : Square L) {t : Tri Γ} (ht : t ∈ L) (i : Fin 3) :
    complete sq i (t i) (t (i+1)) = t :=
  (sq i _ _).unique (sq i _ _).exists.choose_spec ⟨ht,rfl,rfl⟩

variable [Fintype Γ]

lemma missing (hn : Fintype.card Γ = n) (A : Γ → Prop) (ha : n ≤ {x | A x}.ncard + d) :
    {x | ¬ A x}.ncard ≤ d := by
  have he := ncard_add_ncard_compl {x | A x}
  rw [Nat.card_eq_fintype_card, hn] at he
  change {x | A x}.ncard + {x | ¬ A x}.ncard = n at he
  omega

lemma hit_le (sq : Square L) (i : Fin 3) (x : Γ) (j : Fin 3)
    (hij : j = i+1 ∨ j = i+2) (A : Set Γ) :
    {t ∈ L | t i = x ∧ t j ∈ A}.ncard ≤ A.ncard := by
  refine ncard_le_ncard_of_injOn (fun t => t j) (fun _ h => h.2.2) ?_
  rintro t ⟨ht,htx,-⟩ u ⟨hu,hux,-⟩ he
  rcases hij with rfl|rfl
  · exact unique sq ht hu i (htx.trans hux.symm) he
  · exact unique sq ht hu (i+2) he (by rw [dec_inc,htx,hux])

lemma load (sq : Square L) (i : Fin 3) (x : Γ) (k : Fin 3) (hk : k = i+1 ∨ k = i+2)
    (A B C : Set Γ) (ha : A.ncard ≤ d) (hb : B.ncard ≤ d) (hc : C.ncard + 2*d ≤ K)
    (cover : ∀ t ∈ removed L G, t i = x → t (i+1) ∈ A ∨ t (i+2) ∈ B ∨ t k ∈ C) :
    {t ∈ removed L G | t i = x}.ncard ≤ K := by
  let H (j : Fin 3) (U : Set Γ) := {t ∈ L | t i = x ∧ t j ∈ U}
  have sub : {t ∈ removed L G | t i = x} ⊆ H (i+1) A ∪ (H (i+2) B ∪ H k C) := by
    rintro t ⟨ht,hx⟩
    rcases cover t ht hx with h|h|h
    · exact Or.inl ⟨ht.1,hx,h⟩
    · exact Or.inr (Or.inl ⟨ht.1,hx,h⟩)
    · exact Or.inr (Or.inr ⟨ht.1,hx,h⟩)
  calc
    _ ≤ _ := ncard_le_ncard sub
    _ ≤ (H (i+1) A).ncard + ((H (i+2) B).ncard + (H k C).ncard) :=
      (ncard_union_le _ _).trans (Nat.add_le_add_left (ncard_union_le _ _) _)
    _ ≤ A.ncard + (B.ncard + C.ncard) :=
      Nat.add_le_add (hit_le sq i x _ (Or.inl rfl) A)
        (Nat.add_le_add (hit_le sq i x _ (Or.inr rfl) B) (hit_le sq i x _ hk C))
    _ ≤ K := by omega

lemma index (G : Graph (Fin n) (Fin n) (Fin n)) (sq : Square L)
    (hn : Fintype.card Γ = n) (hbal : G.Balanced) (hden : G.Dense n d)
    (hk : 100 ≤ K) (hlo : 1200*K ≤ n) (hgap : 100*n*d ≤ K^2) :
    ∃ (a b c : Γ ≃ Fin n), ∀ i x, {t ∈ removed L (G.pull a b c) | t i = x}.ncard ≤ K := by
  let a := Fintype.equivFinOfCardEq hn
  let U (z u : Γ) (v : Fin n) := ¬ G.ab (a (complete sq 1 u z 0)) v
  have hU (z u : Γ) : {v | U z u v}.ncard ≤ d :=
    missing (Fintype.card_fin n) _ (hden.a _)
  obtain ⟨b,hb⟩ := simultaneous U hn (by omega) hU hk hlo hgap
  let V : Γ ⊕ Γ → Γ → Fin n → Prop
    | .inl x, u, v => ¬ G.bc (b (complete sq 2 u x 1)) v
    | .inr y, u, v => ¬ G.ca v (a (complete sq 1 y u 0))
  have hV (j : Γ ⊕ Γ) (u : Γ) : {v | V j u v}.ncard ≤ d := by
    cases j with
    | inl x => exact missing (Fintype.card_fin n) _ (hden.b _)
    | inr y =>
      let w := a (complete sq 1 y u 0)
      exact missing (Fintype.card_fin n) (fun v => G.ca v w)
        ((hden.a w).trans_eq (congrArg (· + d) (hbal.a w)))
  obtain ⟨c,hc⟩ := simultaneous V hn (by rw [Fintype.card_sum]; omega) hV hk hlo hgap
  let H := G.pull a b c
  have hd : H.Dense n d := hden.pull a b c
  have he : H.Balanced := hbal.pull a b c
  refine ⟨a,b,c,?_⟩
  intro i x
  rcases show i = 0 ∨ i = 1 ∨ i = 2 by decide +revert with rfl|rfl|rfl
  · refine load sq 0 x 2 (by decide)
      {u | ¬ H.ab x u} {u | ¬ H.ca u x} {u | V (.inl x) u (c u)}
      (missing hn _ (hd.a x)) (missing hn _ ((hd.a x).trans_eq (congrArg (· + d) (he.a x))))
      (hc (.inl x)) ?_
    rintro t ⟨ht,ha|hb'|hc'⟩ rfl
    · exact Or.inl ha
    · right; right
      change ¬ G.bc (b (complete sq 2 (t 2) (t 0) 1)) (c (t 2))
      rw [show complete sq 2 (t 2) (t 0) = t from complete_eq sq ht 2]
      exact hb'
    · exact Or.inr (Or.inl hc')
  · refine load sq 1 x 2 (by decide)
      {u | ¬ H.bc x u} {u | ¬ H.ab u x} {u | V (.inr x) u (c u)}
      (missing hn _ (hd.b x)) (missing hn _ ((hd.b x).trans_eq (congrArg (· + d) (he.b x))))
      (hc (.inr x)) ?_
    rintro t ⟨ht,ha|hb'|hc'⟩ rfl
    · exact Or.inr (Or.inl ha)
    · exact Or.inl hb'
    · right; right
      change ¬ G.ca (c (t 2)) (a (complete sq 1 (t 1) (t 2) 0))
      rw [show complete sq 1 (t 1) (t 2) = t from complete_eq sq ht 1]
      exact hc'
  · refine load sq 2 x 1 (by decide)
      {u | ¬ H.ca x u} {u | ¬ H.bc u x} {u | U x u (b u)}
      (missing hn _ (hd.c x)) (missing hn _ ((hd.c x).trans_eq (congrArg (· + d) (he.c x))))
      (hb x) ?_
    rintro t ⟨ht,ha|hb'|hc'⟩ rfl
    · right; right
      change ¬ G.ab (a (complete sq 1 (t 1) (t 2) 0)) (b (t 1))
      rw [show complete sq 1 (t 1) (t 2) = t from complete_eq sq ht 1]
      exact ha
    · exact Or.inr (Or.inl hb')
    · exact Or.inl hc'

end Rota.Triangle.Index
