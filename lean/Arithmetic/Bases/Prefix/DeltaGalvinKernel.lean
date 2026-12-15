import Arithmetic.Bases.Arrays.RotaRegularColor

/-!
# Kernel orientation for a bipartite multigraph

Use a fixed edge coloring to order incident edges, in opposite directions
at the two parts. The proof follows Galvin's stable matching argument.
-/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Galvin

variable {E A B : Type*} [Finite E] {d : ℕ}
    {l : E → A} {r : E → B} {c : E → Fin d} {P W K U : Set E} {e f : E}

structure Reference (l : E → A) (r : E → B) (c : E → Fin d) : Prop where
  left : ∀ e f, l e = l f → c e = c f → e = f
  right : ∀ e f, r e = r f → c e = c f → e = f

def Conflict (l : E → A) (r : E → B) (e f : E) := l e = l f ∨ r e = r f

def Prefer (l : E → A) (r : E → B) (c : E → Fin d) (e f : E) :=
  (l e = l f ∧ c f < c e) ∨ (r e = r f ∧ c e < c f)

def defeated (r : E → B) (c : E → Fin d) (P : Set E) (e : E) :=
  ∃ f ∈ P, r e = r f ∧ c e < c f

def proposals (l : E → A) (r : E → B) (c : E → Fin d) (W P : Set E) :=
  P ⊆ W ∧ ∀ e ∈ P, ∀ f ∈ W, l e = l f → c f < c e → defeated r c P f

def stable (l : E → A) (r : E → B) (c : E → Fin d) (W K : Set E) :=
  K ⊆ W ∧ (∀ e ∈ K, ∀ f ∈ K, Conflict l r e f → e = f) ∧
    ∀ e ∈ W \ K, ∃ f ∈ K, Prefer l r c e f

omit [Finite E] in
lemma Reference.bound (h : Reference l r c) (e : E) :
    {f | Prefer l r c e f}.ncard < d := by
  let S := {f | Prefer l r c e f}
  have hi : S.ncard ≤ (univ \ {c e}).ncard := by
    refine ncard_le_ncard_of_injOn c ?_ ?_
    · rintro f (hf|hf)
      · exact ⟨mem_univ _,hf.2.ne⟩
      exact ⟨mem_univ _,hf.2.ne'⟩
    rintro f (hf|hf) g (hg|hg) he
    · exact h.left _ _ (hf.1.symm.trans hg.1) he
    · exact ((hg.2.trans (he ▸ hf.2)).false).elim
    · exact ((hf.2.trans (he.symm ▸ hg.2)).false).elim
    exact h.right _ _ (hf.1.symm.trans hg.1) he
  have ht := ncard_diff_singleton_add_one (mem_univ (c e))
  rw [ncard_univ,Nat.card_fin] at ht
  change S.ncard < d
  omega

omit [Finite E] in
lemma proposals.extend (h : proposals l r c W P) (he : e ∈ W)
    (hh : ∀ f ∈ W, l e = l f → c f < c e → defeated r c P f) :
    proposals l r c W (insert e P) := by
  refine ⟨insert_subset he h.1,?_⟩
  intro p hp f hf hl hc
  have ht : defeated r c P f := by
    rcases hp with rfl|hp
    · exact hh f hf hl hc
    exact h.2 p hp f hf hl hc
  obtain ⟨g,hg,he'⟩ := ht
  exact ⟨g,mem_insert_of_mem _ hg,he'⟩

lemma proposed (h : Maximal (proposals l r c W) P) (he : e ∈ W)
    (hn : ¬ defeated r c P e) :
    ∃ f ∈ P, ¬ defeated r c P f ∧ l e = l f ∧ c f ≤ c e := by
  let S := {f ∈ W | ¬ defeated r c P f ∧ l e = l f}
  obtain ⟨f,⟨hf,hh,hl⟩,hm⟩ := Set.Finite.exists_minimalFor c S (Set.toFinite _)
    ⟨e,he,hn,rfl⟩
  have ht : ∀ g ∈ W, l f = l g → c g < c f → defeated r c P g := by
    intro g hg heq hc
    by_contra hn'
    exact hc.not_ge (hm ⟨hg,hn',hl.trans heq⟩ hc.le)
  have hc : c f ≤ c e := le_of_not_gt fun he' ↦
    he'.not_ge (hm ⟨he,hn,rfl⟩ he'.le)
  exact ⟨f,(show insert f P ⊆ P from h.2 (h.1.extend hf ht) (subset_insert _ _))
    (mem_insert _ _),hh,hl,hc⟩

lemma winner (h : defeated r c P e) :
    ∃ f ∈ P, ¬ defeated r c P f ∧ r e = r f ∧ c e < c f := by
  let S := {f ∈ P | r e = r f}
  obtain ⟨g,hg,hr,hc⟩ := h
  obtain ⟨f,⟨hf,hh⟩,hm⟩ := Set.Finite.exists_maximalFor c S (Set.toFinite _) ⟨g,hg,hr⟩
  have ht : c g ≤ c f := le_of_not_gt fun ht ↦ ht.not_ge (hm ⟨hg,hr⟩ ht.le)
  refine ⟨f,hf,?_,hh,hc.trans_le ht⟩
  rintro ⟨g,hg,he,hl⟩
  exact hl.not_ge (hm ⟨hg,hh.trans he⟩ hl.le)

lemma Reference.kernel (h : Reference l r c) (W : Set E) :
    ∃ K, stable l r c W K := by
  let U := {P | proposals l r c W P}
  have hu : U.Nonempty := ⟨∅,empty_subset _,fun _ he ↦ (notMem_empty _ he).elim⟩
  obtain ⟨P,hp⟩ := (Set.toFinite U).exists_maximal hu
  change Maximal (proposals l r c W) P at hp
  let K := {e ∈ P | ¬ defeated r c P e}
  refine ⟨K,fun _ he ↦ hp.1.1 he.1,?_,?_⟩
  · rintro e ⟨he,he'⟩ f ⟨hf,hf'⟩ (hh|hh)
    · rcases lt_trichotomy (c e) (c f) with hl|hl|hl
      · exact (he' (hp.1.2 _ hf _ (hp.1.1 he) hh.symm hl)).elim
      · exact h.left _ _ hh hl
      exact (hf' (hp.1.2 _ he _ (hp.1.1 hf) hh hl)).elim
    rcases lt_trichotomy (c e) (c f) with hl|hl|hl
    · exact (he' ⟨f,hf,hh,hl⟩).elim
    · exact h.right _ _ hh hl
    exact (hf' ⟨e,he,hh.symm,hl⟩).elim
  rintro e ⟨he,hn⟩
  by_cases hd : defeated r c P e
  · obtain ⟨f,hf,hn',hh⟩ := winner hd
    exact ⟨f,⟨hf,hn'⟩,.inr hh⟩
  obtain ⟨f,hf,hn',hl,hc⟩ := proposed hp he hd
  have hh : c f ≠ c e := fun he' ↦ hn ((h.left _ _ hl he'.symm).symm ▸
    (show f ∈ K from ⟨hf,hn'⟩))
  exact ⟨f,⟨hf,hn'⟩,.inl ⟨hl,hc.lt_of_ne hh⟩⟩

end Rota.Delta.Galvin
