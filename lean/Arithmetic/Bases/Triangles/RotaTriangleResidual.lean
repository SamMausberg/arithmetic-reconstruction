import Arithmetic.Bases.Triangles.RotaTriangleIndex

/-!
# The balanced residual graph

Each removed reference triangle accounts for one incoming and one outgoing
pair at every vertex it contains. Removing all missing pairs preserves this
balance. An AB edge left over in the residual graph must have been removed
on account of one of the other two pairs.
-/

noncomputable section
namespace Rota.Triangle
open Set
open scoped Classical

namespace Index

variable {Γ : Type*} {n d K : ℕ} {L P : Set (Tri Γ)} {G : Graph Γ Γ Γ}

lemma outgoing (sq : Square L) (sub : P ⊆ L) (i : Fin 3) (x : Γ) :
    {y | pair P i x y}.ncard = {t ∈ P | t i = x}.ncard := by
  have he : {y | pair P i x y} = (fun t : Tri Γ => t (i+1)) '' {t ∈ P | t i = x} := by
    ext y
    exact ⟨fun ⟨t,ht,hx,hy⟩ => ⟨t,⟨ht,hx⟩,hy⟩, fun ⟨t,⟨ht,hx⟩,hy⟩ => ⟨t,ht,hx,hy⟩⟩
  rw [he]
  apply ncard_image_of_injOn
  rintro t ⟨ht,hx⟩ u ⟨hu,hy⟩ h
  exact unique sq (sub ht) (sub hu) i (hx.trans hy.symm) h

lemma incoming (sq : Square L) (sub : P ⊆ L) (i : Fin 3) (y : Γ) :
    {x | pair P i x y}.ncard = {t ∈ P | t (i+1) = y}.ncard := by
  have he : {x | pair P i x y} = (fun t : Tri Γ => t i) '' {t ∈ P | t (i+1) = y} := by
    ext x
    exact ⟨fun ⟨t,ht,hx,hy⟩ => ⟨t,⟨ht,hy⟩,hx⟩, fun ⟨t,⟨ht,hy⟩,hx⟩ => ⟨t,ht,hx,hy⟩⟩
  rw [he]
  apply ncard_image_of_injOn
  rintro t ⟨ht,hx⟩ u ⟨hu,hy⟩ h
  exact unique sq (sub ht) (sub hu) i h (hx.trans hy.symm)

variable [Fintype Γ]

private lemma kept (A B : Γ → Prop) (h : ∀ x, ¬ A x → B x) :
    {x | A x ∧ B x}.ncard + {x | ¬ A x}.ncard = {x | B x}.ncard := by
  have hd : Disjoint {x | A x ∧ B x} {x | ¬ A x} :=
    Set.disjoint_left.mpr (fun _ hx hy => hy hx.1)
  have he : {x | A x ∧ B x} ∪ {x | ¬ A x} = {x | B x} := by
    ext x
    by_cases ha : A x
    · simp [ha]
    · simp [ha, h x ha]
  rw [← ncard_union_eq hd, he]

private lemma vertex (A B C D : Γ → Prop) (eq : {x | A x}.ncard = {x | B x}.ncard)
    (ha : ∀ x, ¬ A x → C x) (hb : ∀ x, ¬ B x → D x)
    (eq' : {x | C x}.ncard = {x | D x}.ncard) (le : {x | C x}.ncard ≤ K) :
    {x | A x ∧ C x}.ncard ≤ K ∧
    {x | A x ∧ C x}.ncard = {x | B x ∧ D x}.ncard := by
  have hs (E : Γ → Prop) : {x | E x}.ncard + {x | ¬ E x}.ncard = Nat.card Γ :=
    ncard_add_ncard_compl {x | E x}
  have h1 := hs A
  have h2 := hs B
  have h3 := kept A C ha
  have h4 := kept B D hb
  omega

private lemma defect_count (hn : Fintype.card Γ = n) (A : Γ → Γ → Prop)
    (ha : ∀ x, n ≤ {y | A x y}.ncard + d) :
    {p : Γ × Γ | ¬ A p.1 p.2}.ncard ≤ n*d := by
  apply Int.ofNat_le.mp
  rw [← count, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _ : Γ, (d : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      rw [count]
      exact_mod_cast missing hn (A x) (ha x)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, Int.natCast_mul]

private lemma cross_count (sq : Square L) (hn : Fintype.card Γ = n)
    (hd : G.Dense n d) :
    {p : Γ × Γ | G.ab p.1 p.2 ∧ pair (removed L G) 0 p.1 p.2}.ncard ≤ 2*n*d := by
  let W (i : Fin 3) (A : Γ → Γ → Prop) := {t ∈ L | ¬ A (t i) (t (i+1))}
  have bound (i : Fin 3) (A : Γ → Γ → Prop)
      (ha : ∀ x, n ≤ {y | A x y}.ncard + d) : (W i A).ncard ≤ n*d := by
    refine le_trans ?_ (defect_count hn A ha)
    refine ncard_le_ncard_of_injOn (fun t => (t i,t (i+1))) (fun _ h => h.2) ?_
    intro t ht u hu h
    exact unique sq ht.1 hu.1 i (congrArg Prod.fst h) (congrArg Prod.snd h)
  have sub : {p : Γ × Γ | G.ab p.1 p.2 ∧ pair (removed L G) 0 p.1 p.2} ⊆
      (fun t : Tri Γ => (t 0,t 1)) '' (W 1 G.bc ∪ W 2 G.ca) := by
    rintro ⟨x,y⟩ ⟨h,t,⟨ht,ht'⟩,hx,hy⟩
    change t 0 = x at hx
    change t 1 = y at hy
    subst x; subst y
    refine ⟨t, ?_, rfl⟩
    rcases ht' with ha|hb|hc
    · exact False.elim (ha h)
    · exact Or.inl ⟨ht,hb⟩
    · exact Or.inr ⟨ht,hc⟩
  calc
    _ ≤ _ := ncard_le_ncard sub
    _ ≤ (W 1 G.bc ∪ W 2 G.ca).ncard := ncard_image_le
    _ ≤ _ := ncard_union_le _ _
    _ ≤ n*d + n*d := Nat.add_le_add (bound 1 G.bc hd.b) (bound 2 G.ca hd.c)
    _ = _ := by ring

lemma residual_of_load (sq : Square L) (hn : Fintype.card Γ = n)
    (hbal : G.Balanced) (hden : G.Dense n d)
    (hload : ∀ i x, {t ∈ removed L G | t i = x}.ncard ≤ K) :
    ∃ R P, Residual n d K L G R P := by
  let P := removed L G
  let R : Graph Γ Γ Γ := ⟨
    fun x y => G.ab x y ∧ pair P 0 x y,
    fun y z => G.bc y z ∧ pair P 1 y z,
    fun z x => G.ca z x ∧ pair P 2 z x⟩
  have sub : P ⊆ L := fun _ h => h.1
  have ha (x y : Γ) (h : ¬ G.ab x y) : pair P 0 x y := by
    obtain ⟨t,⟨ht,rfl,rfl⟩,-⟩ := sq 0 x y
    exact ⟨t,⟨ht,Or.inl h⟩,rfl,rfl⟩
  have hb (y z : Γ) (h : ¬ G.bc y z) : pair P 1 y z := by
    obtain ⟨t,⟨ht,rfl,rfl⟩,-⟩ := sq 1 y z
    exact ⟨t,⟨ht,Or.inr (Or.inl h)⟩,rfl,rfl⟩
  have hc (z x : Γ) (h : ¬ G.ca z x) : pair P 2 z x := by
    obtain ⟨t,⟨ht,rfl,rfl⟩,-⟩ := sq 2 z x
    exact ⟨t,⟨ht,Or.inr (Or.inr h)⟩,rfl,rfl⟩
  have a (x : Γ) := vertex (G.ab x) (fun z => G.ca z x) (pair P 0 x) (fun z => pair P 2 z x)
    (hbal.a x) (ha x) (fun z => hc z x)
    ((outgoing sq sub 0 x).trans (incoming sq sub 2 x).symm)
    ((outgoing sq sub 0 x).trans_le (hload 0 x))
  have b (y : Γ) := vertex (G.bc y) (fun x => G.ab x y) (pair P 1 y) (fun x => pair P 0 x y)
    (hbal.b y) (hb y) (fun x => ha x y)
    ((outgoing sq sub 1 y).trans (incoming sq sub 0 y).symm)
    ((outgoing sq sub 1 y).trans_le (hload 1 y))
  have c (z : Γ) := vertex (G.ca z) (fun y => G.bc y z) (pair P 2 z) (fun y => pair P 1 y z)
    (hbal.c z) (hc z) (fun y => hb y z)
    ((outgoing sq sub 2 z).trans (incoming sq sub 1 z).symm)
    ((outgoing sq sub 2 z).trans_le (hload 2 z))
  exact ⟨R,P,⟨fun x => (a x).2, fun y => (b y).2, fun z => (c z).2⟩,
    fun x => (a x).1, fun y => (b y).1, fun z => (c z).1,
    cross_count sq hn hden, sub, hload,
    fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ha, hb, hc⟩

end Index

theorem residual (Γ : Type*) [Fintype Γ] : ResidualAssertion Γ := by
  intro n d K L G sq hn hbal hden hk hlo hgap
  obtain ⟨a,b,c,hload⟩ := Index.index G sq hn hbal hden hk hlo hgap
  exact ⟨a,b,c,Index.residual_of_load sq hn (hbal.pull a b c) (hden.pull a b c) hload⟩

end Rota.Triangle
