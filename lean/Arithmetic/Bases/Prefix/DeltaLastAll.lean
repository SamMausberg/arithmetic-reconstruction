import Arithmetic.Bases.Prefix.DeltaLastFive

/-! Induction in steps of two, with terminal blocks of size two or
    five. The incidence of the retained ordinary labels factors into
    perfect matchings. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite α] [Fintype ι] {R : Rank α}
  {B X : Set α} {n : ℕ}

theorem Last.of_bases {R : Rank α} {B X : Set α} (hB : R.Base B) (hX : R.Base X)
    (hn : B.ncard = 2 ∨ 4 ≤ B.ncard) : Last R B X := by
  rcases hn with h₂ | h₄
  · exact Last.pair ((R.base_ncard hB).symm.trans h₂) h₂ hX
  by_cases h₅ : B.ncard = 5
  · exact Last.five hB hX h₅
  obtain ⟨a,ha,b,hb,hab⟩ := (one_lt_ncard).mp (show 1 < B.ncard by omega)
  let U : Set α := {a,b}
  let V := B \ U
  have hs : U ⊆ B := pair_subset_iff.mpr ⟨ha,hb⟩
  have hu : U ∪ V = B := union_diff_cancel hs
  have hd : Disjoint U V := disjoint_sdiff_right
  obtain ⟨P,Q,hv,he,hP,hQ⟩ := Rank.partition_exchange hB hX hu hd
  have hU := hB.complement hu hd
  have hV := hB.complement ((union_comm _ _).trans hu) hd.symm
  have hc : U.ncard = 2 := ncard_pair hab
  have ht : V.ncard + 2 = B.ncard :=
    (congrArg (V.ncard + ·) hc.symm).trans (ncard_diff_add_ncard_of_subset hs)
  exact Last.join hB hu hd hv he
    (Last.pair (((R.over V).base_ncard hU).symm.trans hc) hc hP)
    (Last.of_bases hV hQ (by omega))
termination_by B.ncard
decreasing_by change V.ncard < B.ncard; omega

lemma regular_rows {T : ι → Set α} {k : ℕ} (hs : ∀ i, T i ⊆ B)
    (hd : ∀ i, (T i).ncard = k) (hv : ∀ b ∈ B, {i | b ∈ T i}.ncard = k) :
    ∃ P : Fin k → ι → α, (∀ r, BijOn (P r) univ B) ∧
      ∀ i, range (fun r ↦ P r i) = T i := by
  let E := {p : ι × α // p.2 ∈ T p.1}
  let l (e : E) := e.val.1
  let r (e : E) : B := ⟨e.val.2,hs _ e.property⟩
  have hl (i : ι) : {e | l e = i}.ncard = k := by
    rw [← hd i]
    apply ncard_of_bijOn (f := fun e : E ↦ e.val.2)
    refine ⟨?_,?_,?_⟩
    · rintro ⟨⟨j,a⟩,ha⟩ he
      change j = i at he
      exact he ▸ ha
    · intro e he f hf hh
      exact Subtype.ext (Prod.ext ((show l e = i from he).trans (show l f = i from hf).symm) hh)
    · intro a ha
      exact ⟨⟨(i,a),ha⟩,rfl,rfl⟩
  have hr (b : B) : {e | r e = b}.ncard = k := by
    rw [← hv b.val b.property]
    apply ncard_of_bijOn (f := l)
    refine ⟨?_,?_,?_⟩
    · intro e he
      have hh : e.val.2 = b.val := congrArg Subtype.val (show r e = b from he)
      exact hh ▸ e.property
    · intro e he f hf hh
      have hr' : r e = r f := (show r e = b from he).trans (show r f = b from hf).symm
      exact Subtype.ext (Prod.ext hh (congrArg Subtype.val hr'))
    · intro i hi
      exact ⟨⟨(i,b.val),hi⟩,rfl,rfl⟩
  obtain ⟨col,hL,hR⟩ := Rota.Regular.edge_color hl hr
  have hh (c : Fin k) (i : ι) : ∃ e, l e = i ∧ col e = c :=
    (hL i).surjOn (mem_univ c)
  choose u hu hc using hh
  let f (c : Fin k) (i : ι) := (r (u c i)).val
  have hf (c : Fin k) : BijOn (f c) univ B := by
    refine ⟨fun _ _ ↦ (r _).property,?_,?_⟩
    · intro i _ j _ he
      have hr' : r (u c i) = r (u c j) := Subtype.ext he
      have he' := (hR _).injOn (show r (u c i) = r (u c i) from rfl)
        hr'.symm ((hc c i).trans (hc c j).symm)
      exact (hu c i).symm.trans ((congrArg l he').trans (hu c j))
    · intro a ha
      obtain ⟨e,he,hcol⟩ := (hR ⟨a,ha⟩).surjOn (mem_univ c)
      have he' := (hL (l e)).injOn (show l (u c (l e)) = _ from hu _ _)
        (show l e = l e from rfl) ((hc _ _).trans hcol.symm)
      exact ⟨l e,mem_univ _,congrArg Subtype.val
        ((congrArg r he').trans (show r e = ⟨a,ha⟩ from he))⟩
  refine ⟨f,hf,?_⟩
  intro i
  apply Subset.antisymm
  · rintro _ ⟨c,rfl⟩
    have hh : f c i ∈ T (l (u c i)) := (u c i).property
    rwa [hu] at hh
  intro a ha
  let e : E := ⟨(i,a),ha⟩
  have he := (hL i).injOn (show l (u (col e) i) = i from hu _ _)
    (show l e = i from rfl) (hc _ _)
  exact ⟨col e,congrArg (fun t ↦ (r t).val) he⟩

/-- The n−1 entries of a last-row prefix column. -/
def lastSet (P : Fin (n-2) → Fin n → α) (x : Fin n → α) (i : Fin n) :=
  insert (x i) (range fun r ↦ P r i)

theorem last_array (hB : R.Base B) (hX : R.Base X) (hr : R univ = n)
    (hn : n = 2 ∨ 4 ≤ n) :
    ∃ (P : Fin (n-2) → Fin n → α) (x : Fin n → α),
      (∀ r, BijOn (P r) univ B) ∧ BijOn x univ X ∧
      (∀ i, R (lastSet P x i) + 1 = n) ∧
      ∀ S, R S ≤ ∑ i, R.over (lastSet P x i) S := by
  have hb := (R.base_ncard hB).trans hr
  obtain ⟨I,hI,⟨h⟩⟩ := Last.of_bases hB hX (by rwa [hb])
  letI : Fintype I := hI
  have hi : Nat.card I = n := by
    rw [← ncard_univ,ncard_of_bijOn h.bij,R.base_ncard hX,hr]
  let T (i : I) := B \ h.gap i
  have hd (i : I) : (T i).ncard = n-2 := by
    have hh := ncard_diff_add_ncard_of_subset (h.sub i)
    rw [h.two,hb] at hh
    unfold T
    omega
  have hv (b : α) (hb : b ∈ B) : {i | b ∈ T i}.ncard = n-2 := by
    have hh := ncard_add_ncard_compl {i | b ∈ h.gap i}
    rw [h.twice _ hb,hi] at hh
    rw [show {i | b ∈ T i} = {i | b ∈ h.gap i}ᶜ by ext; simp [T,hb]]
    omega
  obtain ⟨P,hp,hc⟩ := regular_rows (fun _ ↦ diff_subset) hd hv
  obtain ⟨e⟩ : Nonempty (Fin n ≃ I) := Finite.card_eq.mp (by rw [Nat.card_fin,hi])
  have he : BijOn e univ univ :=
    ⟨mapsTo_univ _ _,e.injective.injOn,fun i _ ↦ ⟨e.symm i,mem_univ _,e.apply_symm_apply _⟩⟩
  refine ⟨fun r ↦ P r ∘ e,h.extra ∘ e,fun r ↦ (hp r).comp he,h.bij.comp he,?_,?_⟩
  · intro i
    simp only [lastSet,comp_apply,hc]
    exact (h.rank (e i)).trans hr
  intro S
  simp only [lastSet,comp_apply,hc]
  exact (h.total S).trans_eq
    (Equiv.sum_comp e (fun i ↦ R.over (insert (h.extra i) (B \ h.gap i)) S)).symm

end Rota.Delta
