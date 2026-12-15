import Arithmetic.Bases.Types.RotaRepeatProfile

/-! Convert labelled point profiles to rows without assuming disjoint bases. -/
noncomputable section
open scoped Classical
open Finset
namespace Rota.Repeat
open Binary

variable {α ι κ : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    {R : Rank α} {A B C D X Y : Finset α} {P Q : ι → Finset α}
    {n m a b c d u v s t l : ℕ}

lemma assign (T : Type*) [Fintype T] (h : Profile A P t t) (ht : Fintype.card T = t) :
    ∃ g : T → ↥A → ι, (∀ i, Function.Injective (g i)) ∧
      ∀ x : ↥A, ∀ j, x.val ∈ P j ↔ ∃ i, g i x = j := by
  obtain ⟨e⟩ := Profile.split (s := 1) (by simpa using h : Profile A P t (1*t))
  let w : T ≃ Fin t := Fintype.equivOfCardEq (by rw [ht,Fintype.card_fin])
  choose f hf hf' using fun i (x : ↥A) ↦ e.at_point x x.property (w i)
  refine ⟨fun i x ↦ (f i x).fst, ?_, ?_⟩
  · intro i x y hxy
    have he : f i x = f i y := e.unique _ _ hxy (Subsingleton.elim _ _)
      ((hf' i x).trans (hf' i y).symm)
    exact Subtype.ext ((hf i x).symm.trans ((congrArg pt he).trans (hf i y)))
  · intro x j
    constructor
    · intro hx
      let z : Edge P := ⟨j,x.val,hx⟩
      obtain ⟨i,hw⟩ := w.surjective (e.color z)
      have he : f i x = z := e.proper _ _ (hf i x) ((hf' i x).trans hw)
      exact ⟨i, congrArg Sigma.fst he⟩
    · rintro ⟨i,rfl⟩
      rw [← hf i x]
      exact (f i x).2.property

def number (r : ι → κ) (k : κ) := Fintype.card {i // r i = k}

omit [Fintype κ] in
lemma number_eq (r : ι → κ) (k : κ) : number r k = {i | r i = k}.ncard := by
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  rfl

lemma sum_number (r : ι → κ) : ∑ k, number r k = Fintype.card ι := by
  unfold number
  rw [← Fintype.card_sigma]
  exact Fintype.card_congr (Equiv.sigmaFiberEquiv r)

omit [Fintype κ] in
lemma realize {M : Matroid α} {B : ι → Set α} {U : κ → Finset α}
    {V : κ → ι → Finset α} {r : ι → κ}
    (hr : M.eRank = Fintype.card ι)
    (hB : ∀ i, B i = ↑(U (r i)))
    (hV : ∀ k, Profile (U k) (V k) (number r k) (number r k))
    (hfull : ∀ j, M.eRk (⋃ k, ↑(V k j)) = Fintype.card ι) :
    Rearrangement M B := by
  choose g hg hg' using fun k ↦ assign {i // r i = k} (hV k) rfl
  have hs (i : ι) (x : α) (hx : x ∈ B i) : x ∈ U (r i) := by
    rw [hB] at hx
    exact hx
  let b (z : Labels B) := g (r z.1) ⟨z.1,rfl⟩ ⟨point z,hs _ _ z.2.property⟩
  have hi (j : ι) : Set.InjOn (Sigma.fst : Labels B → ι) (fiber b j) := by
    rintro ⟨i,x⟩ hx ⟨l,y⟩ hy he
    change i = l at he
    subst l
    have hq : (⟨x.val,hs i _ x.property⟩ : ↥(U (r i))) = ⟨y.val,hs i _ y.property⟩ :=
      hg _ ⟨i,rfl⟩ ((show b ⟨i,x⟩ = j from hx).trans (show b ⟨i,y⟩ = j from hy).symm)
    have hxy : x = y := Subtype.ext (congrArg (fun z : ↥(U (r i)) ↦ z.val) hq)
    rw [hxy]
  have he (j : ι) : point '' fiber b j = ⋃ k, ↑(V k j) := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine Set.mem_iUnion.mpr ⟨r z.1,?_⟩
      exact (hg' _ ⟨point z,hs _ _ z.2.property⟩ j).mpr ⟨⟨z.1,rfl⟩,hz⟩
    · intro hx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hx
      have hx' : x ∈ U k := (hV k).sub _ hk
      obtain ⟨⟨i,hi⟩,hi'⟩ := (hg' k ⟨x,hx'⟩ j).mp hk
      subst k
      have him : x ∈ B i := by rw [hB]; exact hx'
      exact ⟨⟨i,x,him⟩,hi',rfl⟩
  have hf (j : ι) : (fiber b j).Finite := Set.Finite.of_injOn
    (Set.mapsTo_univ _ _) (hi j) (Set.toFinite _)
  have hcard (j : ι) :
      (point '' fiber b j).ncard = (fiber b j).ncard ∧
      (point '' fiber b j).encard = Fintype.card ι := by
    have hc : (fiber b j).ncard ≤ (Set.univ : Set ι).ncard :=
      Set.ncard_le_ncard_of_injOn _ (fun _ _ ↦ trivial) (hi j)
    rw [Set.ncard_univ,Nat.card_eq_fintype_card] at hc
    have h1 := M.eRk_le_encard (point '' fiber b j)
    rw [show M.eRk (point '' fiber b j) = Fintype.card ι by rw [he,hfull],
      ← ((hf j).image point).cast_ncard_eq] at h1
    have h2 : Fintype.card ι ≤ (point '' fiber b j).ncard := by exact_mod_cast h1
    have h3 : (point '' fiber b j).ncard ≤ (fiber b j).ncard := Set.ncard_image_le (hf j)
    refine ⟨by omega,?_⟩
    rw [← ((hf j).image point).cast_ncard_eq]
    exact congrArg Nat.cast (show (point '' fiber b j).ncard = Fintype.card ι by omega)
  refine ⟨b,hi,fun j ↦ Set.injOn_of_ncard_image_eq (hcard j).1 (hf j),?_⟩
  intro j
  have hfin := (hf j).image point
  have hind : M.Indep (point '' fiber b j) := by
    rw [Matroid.indep_iff_eRk_eq_encard_of_finite hfin,(hcard j).2,he,hfull]
  exact hind.isBase_of_eRk_ge hfin (by rw [he,hfull,hr])

end Rota.Repeat
