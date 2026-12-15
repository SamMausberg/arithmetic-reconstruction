import Arithmetic.Bases.Binary.RotaBinaryRado
import Mathlib.Combinatorics.Matroid.Rank.ENat

/-!
# Matroid formulation of simultaneous binary requests

The base matroids may have arbitrary ground types. Only the sets of offered
representatives and the number of positions are required to be finite.
-/
open Finset
open scoped Classical

noncomputable section
namespace Rota.Binary

variable {ι α β : Type*} [DecidableEq ι] [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
private theorem nat_eRk (M : Matroid α) (A : Finset α) :
    ((M.eRk A).toNat : ℕ∞) = M.eRk A := by
  apply ENat.coe_toNat
  have h := M.eRk_le_encard A
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact (lt_of_le_of_lt h (by simp)).ne

/-- The finite-set rank of a matroid. -/
def ofMatroid (M : Matroid α) : Rank α where
  val A := (M.eRk A).toNat
  empty := by simp
  mono := by
    intro A B h
    have hle := M.eRk_mono (coe_subset.mpr h)
    rw [← nat_eRk M A, ← nat_eRk M B] at hle
    exact_mod_cast hle
  sub A B := by
    have hh := M.eRk_inter_add_eRk_union_le A B
    rw [← coe_inter, ← coe_union, ← nat_eRk M (A ∩ B), ← nat_eRk M (A ∪ B),
      ← nat_eRk M A, ← nat_eRk M B] at hh
    exact_mod_cast hh

theorem ofMatroid_coe (M : Matroid α) (A : Finset α) :
    (ofMatroid M A : ℕ∞) = M.eRk A := nat_eRk M A

theorem ofMatroid_cap (M : Matroid α) (A : Finset α) : ofMatroid M A ≤ A.card := by
  have h := M.eRk_le_encard A
  rw [← ofMatroid_coe, Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

theorem ofMatroid_indep {M : Matroid α} {A : Finset α} :
    M.Indep A ↔ ofMatroid M A = A.card := by
  rw [Matroid.indep_iff_eRk_eq_encard_of_finite A.finite_toSet, ← ofMatroid_coe,
    Set.encard_coe_eq_coe_finsetCard]
  exact Nat.cast_inj

theorem ofMatroid_upper {M : Matroid α} {n : ℕ} (hr : M.eRank = n) (A : Finset α) :
    ofMatroid M A ≤ n := by
  have h := M.eRk_le_eRank A
  rw [← ofMatroid_coe, hr] at h
  exact_mod_cast h

theorem ofMatroid_base {M : Matroid α} {A : Finset α} {n : ℕ} (hr : M.eRank = n)
    (hc : A.card ≤ n) (he : n ≤ ofMatroid M A) : M.IsBase A := by
  have hi : M.Indep A := ofMatroid_indep.mpr (le_antisymm (ofMatroid_cap _ _) (hc.trans he))
  apply hi.isBase_of_eRk_ge A.finite_toSet
  rw [hr, ← ofMatroid_coe]
  exact_mod_cast he

variable {M : Matroid α} {N : Matroid β} {I : Finset ι}
variable {f : Side ι → Finset α} {g : Side ι → Finset β} {w : Word ι}

/-- In each position the two offered sets together span the entire matroid. -/
structure SpanningPairs (M : Matroid α) (I : Finset ι) (f : Side ι → Finset α) : Prop where
  rank : M.eRank = I.card
  ground : ∀ i ∈ I, ∀ b, ↑(f (i,b)) ⊆ M.E
  spans : ∀ i ∈ I, M.eRk (↑(f (i,false)) ∪ ↑(f (i,true))) = M.eRank

/-- No flat contains more than twice its rank in offered sides. -/
def FlatBalance (M : Matroid α) (I : Finset ι) (f : Side ι → Finset α) : Prop :=
  ∀ X : Set α, M.closure X = X →
    ((offered I).filter (fun s ↦ ↑(f s) ⊆ X)).card ≤ 2 * M.eRk X

/-- An actual system of distinct representatives forming a basis. -/
def Realizes (M : Matroid α) (I : Finset ι) (f : Side ι → Finset α) (w : Word ι) : Prop :=
  ∃ u : ι → α, (∀ i ∈ I, u i ∈ f (i, w i)) ∧ Set.InjOn u I ∧ M.IsBase (I.image u)

theorem SpanningPairs.valid (hf : SpanningPairs M I f) :
    Valid ((ofMatroid M).expand f) I := by
  refine ⟨fun A ↦ ofMatroid_upper hf.rank _, fun i hi ↦ ?_⟩
  have h := hf.spans i hi
  rw [hf.rank, ← coe_union, ← ofMatroid_coe] at h
  rw [Rank.expand_apply, pair, biUnion_insert, singleton_biUnion]
  exact Nat.cast_inj.mp h

theorem SpanningPairs.balanced (hf : SpanningPairs M I f) (hb : FlatBalance M I f) :
    Balanced ((ofMatroid M).expand f) I := by
  intro A hA
  let X := A.biUnion f
  have hX : ↑X ⊆ M.E := by
    intro x hx
    obtain ⟨⟨i,b⟩, hi, hx⟩ := mem_biUnion.mp hx
    exact hf.ground i (mem_offered.mp (hA hi)) b hx
  have hsub : A ⊆ (offered I).filter (fun s ↦ ↑(f s) ⊆ M.closure X) := by
    intro s hs
    exact mem_filter.mpr ⟨hA hs, fun x hx ↦
      M.subset_closure X hX (mem_biUnion.mpr ⟨s, hs, hx⟩)⟩
  have hc := hb (M.closure X) (M.closure_closure X)
  rw [M.eRk_closure_eq, ← ofMatroid_coe] at hc
  refine (card_le_card hsub).trans ?_
  rw [Rank.expand_apply]
  exact_mod_cast hc

theorem realizes_iff_feas [Nonempty α] (hf : SpanningPairs M I f) :
    Realizes M I f w ↔ Feas ((ofMatroid M).expand f) I w := by
  constructor
  · rintro ⟨u, hu, hi, hbase⟩
    rw [feas_expand_iff, Rank.rado_iff]
    refine ⟨u, hu, fun J hJ ↦ ?_⟩
    have hj := hbase.indep.subset (coe_subset.mpr (image_mono u hJ))
    rw [ofMatroid_indep.mp hj, card_image_of_injOn (hi.mono (coe_subset.mpr hJ))]
  intro hh
  obtain ⟨u, hu, hi, he⟩ := hh.distinct (ofMatroid_cap M)
  exact ⟨u, hu, hi, ofMatroid_base hf.rank card_image_le he.ge⟩

/-- Two balanced systems of spanning pairs have simultaneous independent
distinct representatives exactly in the absence of an odd split obstruction. -/
theorem simultaneous_representatives [Nonempty α] [Nonempty β]
    (hf : SpanningPairs M I f) (hg : SpanningPairs N I g)
    (bf : FlatBalance M I f) (bg : FlatBalance N I g) :
    (∃ w, Realizes M I f w ∧ Realizes N I g w) ↔
      ¬ Conflict ((ofMatroid M).expand f) ((ofMatroid N).expand g) I := by
  rw [← common_iff_not_conflict hf.valid hg.valid (hf.balanced bf) (hg.balanced bg)]
  exact exists_congr fun _ ↦ and_congr (realizes_iff_feas hf) (realizes_iff_feas hg)

end Rota.Binary
