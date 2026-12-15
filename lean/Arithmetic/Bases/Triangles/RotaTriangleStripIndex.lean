import Arithmetic.Bases.Triangles.RotaTriangleStripFactor

/-!
# Pairing the incident edges to form walks

At each vertex a bijection from the incoming edges to the outgoing edges
exists by balance. Composing three such bijections produces the permutation
factored by the signed strip construction.
-/

noncomputable section
open scoped Classical
namespace Rota.Triangle.Strip

variable {Γ I : Type*}

private abbrev Edge (A : Γ → Γ → Prop) := {p : Γ × Γ | A p.1 p.2}

private def chain [Fintype Γ] (A B : Γ → Γ → Prop)
    (h : ∀ y, {x | A x y}.ncard = {z | B y z}.ncard) : Edge A ≃ Edge B :=
  let m (y : Γ) : {x | A x y} ≃ {z | B y z} :=
    Fintype.equivOfCardEq (by
      have he := h y
      rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
        Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he)
  { toFun := fun p => ⟨(p.val.2, (m p.val.2 ⟨p.val.1,p.property⟩).val),
      (m p.val.2 ⟨p.val.1,p.property⟩).property⟩
    invFun := fun q => ⟨(((m q.val.1).symm ⟨q.val.2,q.property⟩).val, q.val.1),
      ((m q.val.1).symm ⟨q.val.2,q.property⟩).property⟩
    left_inv := fun p => Subtype.ext (Prod.ext
      (congrArg Subtype.val ((m p.val.2).symm_apply_apply ⟨p.val.1,p.property⟩)) rfl)
    right_inv := fun q => Subtype.ext (Prod.ext rfl
      (congrArg Subtype.val ((m q.val.1).apply_symm_apply ⟨q.val.2,q.property⟩))) }

private lemma sum_edge [Fintype I] (A : Γ → Γ → Prop) (e : I ≃ Edge A) (x y : Γ) :
    (∑ i, unit ((e i).val.1 = x ∧ (e i).val.2 = y)) = unit (A x y) := by
  by_cases h : A x y
  · let p : Edge A := ⟨(x,y),h⟩
    have he (i : I) : ((e i).val.1 = x ∧ (e i).val.2 = y) ↔ i = e.symm p := by
      rw [← e.apply_eq_iff_eq_symm_apply]
      exact ⟨fun hi => Subtype.ext (Prod.ext hi.1 hi.2),
        fun hi => by rw [hi]; exact ⟨rfl,rfl⟩⟩
    simp only [he]
    simp [unit, h]
  · have he (i : I) : ¬ ((e i).val.1 = x ∧ (e i).val.2 = y) := by
      rintro ⟨rfl,rfl⟩
      exact h (e i).property
    simp only [he]
    simp [unit, h]

private lemma degree [Fintype Γ] (A : Γ → Γ → Prop) (e : I ≃ Edge A) (x : Γ) :
    {i | (e i).val.1 = x}.ncard ≤ {y | A x y}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (fun i => (e i).val.2) ?_ ?_
  · rintro i hi
    change (e i).val.1 = x at hi
    rw [← hi]
    exact (e i).property
  · intro i hi j hj he
    exact e.injective (Subtype.ext (Prod.ext (hi.trans hj.symm) he))

theorem indexing (Γ : Type) [Fintype Γ] : IndexAssertion Γ := by
  intro R K hb ha hb' hc
  let I := Edge R.ab
  let e : I ≃ Edge R.bc := chain R.ab R.bc (fun y => (hb.b y).symm)
  let f : I ≃ Edge R.ca := e.trans (chain R.bc R.ca (fun z => (hb.c z).symm))
  let σ : Equiv.Perm I := f.trans (chain R.ca R.ab (fun x => (hb.a x).symm))
  obtain ⟨u,v,hu,hv,huv,hfix⟩ := factor σ
  let W : Walk Γ I := {
    a := fun i => i.val.1
    b := fun i => i.val.2
    c := fun i => (e i).val.2
    u := u
    v := v
    fu := hu
    fv := hv
    fixed := fun i h => hfix i ((huv i).symm.trans h) }
  refine ⟨I, inferInstance, W, Nat.card_coe_set_eq {p : Γ × Γ | R.ab p.1 p.2}, ?_⟩
  constructor
  · intro x
    exact (degree R.ab W.next x).trans (ha x)
  · intro y
    exact (degree R.bc e y).trans (hb' y)
  · intro z
    exact (degree R.ca f z).trans (hc z)
  · exact sum_edge R.ab (Equiv.refl I)
  · exact sum_edge R.bc e
  · intro z x
    rw [← sum_edge R.ca f z x]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have he : W.next i = σ i := huv i
    rw [he]
    rfl

end Rota.Triangle.Strip
