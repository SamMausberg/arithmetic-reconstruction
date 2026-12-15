import Arithmetic.Bases.Types.RotaSagePrefix

/-!
# Assembly of the dense repeated-basis theorem

Choose any one type for the last completion. All other types form the
projected prefix. Convert the profiles to the original labelled rows by
decomposing their regular bipartite incidence graphs.
-/
noncomputable section
open scoped Classical
open Finset
namespace Rota
open Binary Repeat
universe u v

namespace Dense

variable {α κ : Type u} [DecidableEq α] [DecidableEq κ] [Fintype κ]
    {R : Rank α} {n k : ℕ} {A : κ → Finset α} {a : κ → ℕ}

lemma profiles (pfx : AllPrefixes.{u}) (last : κ) (hk : 100 ≤ k)
    (hn : threshold k (Fintype.card κ - 1) ≤ n) (ha : ∑ u, a u = n)
    (hdense : ∀ u, n ≤ k*a u) (hr : Bound R n) (hA : ∀ u, Basis R n (A u)) :
    ∃ V : κ → Fin n → Finset α,
      (∀ u, Profile (A u) (V u) (a u) (a u)) ∧
      ∀ j, R (univ.biUnion fun u ↦ V u j) = n := by
  let S := (univ : Finset κ).erase last
  have hS : Fintype.card ↥S = Fintype.card κ - 1 := by
    rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
  have hsum : (∑ i : ↥S, a i.val) + a last = n := by
    have he := sum_subtype S (F := (inferInstance : Fintype ↥S)) (p := fun i ↦ i ∈ S) (fun _ ↦ Iff.rfl) a
    rw [←he]
    exact (sum_erase_add _ a (mem_univ last)).trans ha
  obtain ⟨V,Q,hV,hQ,hfull⟩ := with_last pfx hk (by rw [hS]; exact hn)
    (a := fun i : ↥S ↦ a i.val) (A := fun i : ↥S ↦ A i.val) hsum (hdense last)
    (fun i ↦ hdense i.val) hr (fun i ↦ hA i.val) (hA last)
  let U (i) := if hi : i ∈ S then V ⟨i,hi⟩ else Q
  have hu (i) (hi : i ∈ S) : U i = V ⟨i,hi⟩ := dif_pos hi
  have hl : U last = Q := dif_neg (notMem_erase _ _)
  refine ⟨U,?_,?_⟩
  · intro i
    by_cases hi : i = last
    · subst i
      rw [hl]
      exact hQ
    · have h : i ∈ S := mem_erase.mpr ⟨hi,mem_univ _⟩
      rw [hu i h]
      exact hV ⟨i,h⟩
  · intro j
    have he : (univ.biUnion fun i ↦ U i j) = (univ.biUnion fun i ↦ V i j) ∪ Q j := by
      ext x
      simp only [mem_biUnion,mem_univ,true_and,mem_union]
      constructor
      · rintro ⟨i,hi⟩
        by_cases hit : i = last
        · subst i
          rw [hl] at hi
          exact Or.inr hi
        · have h : i ∈ S := mem_erase.mpr ⟨hit,mem_univ _⟩
          rw [hu i h] at hi
          exact Or.inl ⟨⟨i,h⟩,hi⟩
      · rintro (⟨i,hi⟩ | hx)
        · exact ⟨i.val,by rw [hu i.val i.property]; exact hi⟩
        · exact ⟨last,by rw [hl]; exact hx⟩
    rw [he,hfull]

end Dense

/-- Reduction of Rota's conclusion for dense repeated types to the
simultaneous projected-prefix theorem on finite labelled ground sets. -/
theorem repeated_dense_of (pfx : Dense.AllPrefixes.{u}) {α : Type u} {ι : Type v}
    [Fintype ι] (M : Matroid α) (B : ι → Set α) (k : ℕ) (hk : 100 ≤ k)
    (hn : Dense.threshold k ((Set.range B).ncard - 1) ≤ Fintype.card ι)
    (hr : M.eRank = Fintype.card ι) (hb : ∀ i, M.IsBase (B i))
    (hcount : ∀ i, Fintype.card ι ≤ k*{j | B j = B i}.ncard) :
    Rearrangement M B := by
  letI := (Set.finite_range B).fintype
  let r := Set.rangeFactorization B
  have hn' : 0 < Fintype.card ι := lt_of_lt_of_le (Dense.threshold_pos hk) hn
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hn'
  have hcard : Fintype.card ↥(Set.range B) = (Set.range B).ncard := by
    rw [←Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  have hbase (u : ↥(Set.range B)) : M.IsBase u.val := by
    obtain ⟨i,hi⟩ := u.property
    rw [←hi]
    exact hb i
  have hsize (u) := (hbase u).encard_eq_eRank.trans hr
  let A (u) := (Set.finite_of_encard_eq_coe (hsize u)).toFinset
  have he (u) : (↑(A u) : Set α) = u.val := Set.Finite.coe_toFinset _
  have hA (u) : Basis (ofMatroid M) (Fintype.card ι) (A u) := by
    have hs := hsize u
    rw [←he,Set.encard_coe_eq_coe_finsetCard] at hs
    have hs' : (A u).card = Fintype.card ι := by exact_mod_cast hs
    refine ⟨hs',?_⟩
    rw [←hs',←ofMatroid_indep,he]
    exact (hbase u).indep
  have hB (i) : B i = ↑(A (r i)) := (he (r i)).symm
  have hdense (u) : Fintype.card ι ≤ k*number r u := by
    obtain ⟨i,hi⟩ := u.property
    have hset : {j | r j = u} = {j | B j = B i} := by
      ext j
      simp only [Set.mem_setOf_eq,Subtype.ext_iff,hi]
      rfl
    rw [number_eq,hset]
    exact hcount i
  have bd : Bound (ofMatroid M) (Fintype.card ι) := ⟨ofMatroid_cap M,ofMatroid_upper hr⟩
  obtain ⟨V,hV,hfull⟩ := Dense.profiles pfx (r i₀) hk (by rw [hcard]; exact hn)
    (sum_number r) hdense bd hA
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  apply realize hr hB (fun u ↦ (hV u).reindex e)
  intro j
  have hset : (⋃ u, (↑((V u ∘ e) j) : Set α)) =
      ↑(univ.biUnion fun u ↦ V u (e j)) := by
    ext x
    simp only [Set.mem_iUnion,Function.comp_apply,mem_coe,mem_biUnion,mem_univ,true_and]
  rw [hset,←ofMatroid_coe,hfull]

end Rota
