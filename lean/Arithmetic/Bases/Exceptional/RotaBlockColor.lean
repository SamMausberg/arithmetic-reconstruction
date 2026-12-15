import Arithmetic.Bases.Exceptional.RotaBlockTransport

/-! Reconstruct the repeated rows by factoring the complement of the mask. -/
noncomputable section
namespace Rota.Block
open Matrix
open scoped Classical
variable {I J H K : Type*} [Field K]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]

open Set
variable {P : Type*} [Fintype P] {known : P → Prop} {k : ℕ}

variable {D : I → Set I} {t : ℕ}

omit [DecidableEq I] in
lemma complement_size {S : Set I} (hs : S.ncard = k) (hc : Fintype.card I = t+k) :
    Sᶜ.ncard = t := by
  have h := ncard_add_ncard_compl S
  rw [Nat.card_eq_fintype_card] at h
  omega

omit [DecidableEq I] in
theorem Mask.color (h : Mask D k) (hc : Fintype.card I = t+k) :
    ∃ w : Fin t → Equiv.Perm I, ∀ i j, j ∉ D i ↔ ∃ a, w a i = j := by
  let E := {x : I × I // x.2 ∉ D x.1}
  let l : E → I := fun x => x.val.1
  let r : E → I := fun x => x.val.2
  have hl (i : I) : {e | l e = i}.ncard = t := by
    have hs : r '' {e | l e = i} = (D i)ᶜ := by
      ext j
      constructor
      · rintro ⟨e,he,rfl⟩
        change l e = i at he
        subst i
        exact e.property
      · exact fun hj => ⟨⟨(i,j),hj⟩,rfl,rfl⟩
    have hi : InjOn r {e | l e = i} := fun a ha b hb he =>
      Subtype.ext (Prod.ext ((show l a = i from ha).trans (Eq.symm hb)) he)
    rw [← ncard_image_of_injOn hi,hs]
    exact complement_size (h.size i) hc
  have hr (j : I) : {e | r e = j}.ncard = t := by
    have hs : l '' {e | r e = j} = {i | j ∈ D i}ᶜ := by
      ext i
      constructor
      · rintro ⟨e,he,rfl⟩
        change r e = j at he
        subst j
        exact e.property
      · exact fun hi => ⟨⟨(i,j),hi⟩,rfl,rfl⟩
    have hi : InjOn l {e | r e = j} := fun a ha b hb he =>
      Subtype.ext (Prod.ext he ((show r a = j from ha).trans (Eq.symm hb)))
    rw [← ncard_image_of_injOn hi,hs]
    exact complement_size (h.degree j) hc
  obtain ⟨c,cl,cr⟩ := Regular.edge_color hl hr
  choose e he using fun (a : Fin t) (i : I) => (cl i).surjOn (mem_univ a)
  have he' (a : Fin t) (i : I) : l (e a i) = i := (he a i).1
  have hw (a : Fin t) : Function.Bijective (r ∘ e a) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,rfl⟩
    intro i j hij
    have hh : e a i = e a j :=
      (cr (r (e a j))).injOn hij rfl ((he a i).2.trans (he a j).2.symm)
    exact (he' a i).symm.trans ((congrArg l hh).trans (he' a j))
  refine ⟨fun a => Equiv.ofBijective _ (hw a),?_⟩
  intro i j
  constructor
  · intro hj
    let u : E := ⟨(i,j),hj⟩
    have heq : e (c u) i = u := (cl i).injOn (he' _ i) rfl (he (c u) i).2
    exact ⟨c u,congrArg r heq⟩
  rintro ⟨a,rfl⟩
  have hp : r (e a i) ∉ D (l (e a i)) := (e a i).property
  rw [he'] at hp
  exact hp

end Rota.Block
