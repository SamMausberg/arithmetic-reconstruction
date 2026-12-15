import Arithmetic.Bases.Exchanges.RotaTreeHiggsPack
import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds

/-!
# Choosing protected labels along with the flats

Mark all labels in short circuits and pad each row to twice the marking
budget before choosing flats. The padding is included in the ignored set
during the minimization, so filling any unused quota leaves the spread
inequalities unchanged.
-/

noncomputable section
namespace Rota.Girth

open Matroid Set
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι} {n d : ℕ} {W : Set α}

/-- The union of the short circuits meets each input basis in at most `d` labels. -/
structure ShortCover (M : Matroid α) (c : α → ι) (W : Set α) (n d : ℕ) : Prop where
  covers : ∀ C, M.IsCircuit C → C.ncard ≤ n - d → C ⊆ W
  bound : ∀ i, (W ∩ {x | c x = i}).ncard ≤ d

structure MarkedBatch (M : Matroid α) (c : α → ι) (W : Set α) (n d : ℕ) (q : ℕ := 1001*n) where
  batch : LiftBatch M (2*d) ι
  Z : ι → Set α
  row : ∀ i, batch.D i ⊆ fiber c i
  marked : ∀ x ∈ W, x ∈ batch.D (c x)
  reserved : ∀ i j, batch.D i ⊆ Z j
  blocked : ∀ i j, batch.block i = batch.block j → fiber c i ⊆ Z j
  closed : ∀ j, Closed M (batch.F j)
  spread : ∀ j, Spread M (batch.F j) (Z j) n d q
  mass : ∀ j, n^2 ≤ 2 * (batch.F j \ Z j).ncard

variable [Fintype α] [Fintype ι]

omit [Fintype ι] in
lemma ShortCover.high (hW : ShortCover M c W n d) (hM : M.E = Set.univ)
    {H Z : Set α} (hz : W ⊆ Z) (h : n ≤ (H \ Z).ncard) : n - d ≤ rk M H := by
  obtain ⟨T,ht,hcard⟩ := Set.exists_subset_card_eq ((Nat.sub_le n d).trans h)
  have hi : M.Indep T := by
    by_contra hn
    obtain ⟨C,hc,hdep⟩ := (Matroid.dep_iff.mpr
      ⟨hn,show T ⊆ M.E by simp [hM]⟩).exists_isCircuit_subset
    obtain ⟨x,hx⟩ := hdep.nonempty
    exact (ht (hc hx)).2 (hz (hW.covers C hdep ((Set.ncard_le_ncard hc).trans_eq hcard) hx))
  exact hcard.symm.le.trans ((rk_of_indep hi).symm.le.trans
    (rk_mono M (ht.trans Set.diff_subset)))

omit [Fintype α] in
private lemma padding_bound (hι : Fintype.card ι = n) (R : ι → Set α)
    (hf : ∀ i, (R i).Finite) (hsize : ∀ i, (R i).ncard = 2*d) :
    (⋃ i, R i).ncard ≤ 2*n*d := by
  letI (i : ι) := (hf i).fintype
  let f : (Σ i, R i) → α := fun p ↦ p.2
  have hsub : (⋃ i, R i) ⊆ Set.range f := by
    intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
    exact ⟨⟨i,x,hi⟩,rfl⟩
  rw [← Set.image_univ] at hsub
  refine (Set.ncard_le_ncard hsub).trans (le_trans Set.ncard_image_le ?_)
  rw [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_sigma]
  have hc (i : ι) : Fintype.card (R i) = 2*d := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,hsize]
  simp only [hc,Finset.sum_const,Finset.card_univ,hι,smul_eq_mul]
  exact le_of_eq (by ring)

omit [Fintype ι] in
private lemma fill_lift (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    {A D F R : Set α} (ha : M.IsBase A) (hd : D ⊆ A) (hb : (M.contract F).IsBase D)
    (hhigh : n - d ≤ rk M F) (hw : (W ∩ A).ncard ≤ d)
    (hwr : W ∩ A ⊆ R) (hra : R ⊆ A) (hsize : R.ncard = 2*d) :
    ∃ B, B ⊆ A ∧ W ∩ A ⊆ B ∧ B ⊆ D ∪ R ∧ LiftBase M F (2*d) B := by
  have hcard : D.ncard ≤ d := by
    rw [Set.ncard_def,hb.encard_eq_eRank,Seed.quotient_rank hM hr,ENat.toNat_coe]
    omega
  have hlu : D ∪ (W ∩ A) ⊆ D ∪ R := Set.union_subset_union_right D hwr
  obtain ⟨B,hlo,hup,hbsize⟩ := Set.exists_subsuperset_card_eq hlu
    ((Set.ncard_union_le _ _).trans ((Nat.add_le_add hcard hw).trans_eq (two_mul d).symm))
    (hsize.symm.le.trans (Set.ncard_le_ncard Set.subset_union_right))
  have hba := hup.trans (Set.union_subset hd hra)
  refine ⟨B,hba,Set.subset_union_right.trans hlo,hup,ha.indep.subset hba,hbsize,
    le_antisymm (rk_mono M (Set.subset_univ _)) ?_⟩
  have hs := ((Matroid.contract_spanning_iff (show F ⊆ M.E by simp [hM])).mp hb.spanning).1
  rw [← hM,← hs.closure_eq,rk_closure,Set.union_comm D F]
  exact rk_mono M (Set.union_subset_union_right _ (Set.subset_union_left.trans hlo))

theorem marked_batches (q : ℕ) (hq : 5*d*q ≤ n^2) (hW : ∀ i, (W ∩ {x | c x = i}).ncard ≤ d)
    (hd : 0 < d) (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hα : Fintype.card α = n^2) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    Nonempty (MarkedBatch M c W n d q) := by
  choose R hwr hra hsize using fun i ↦ Set.exists_subsuperset_card_eq
    (show W ∩ {x | c x = i} ⊆ {x | c x = i} from Set.inter_subset_right)
    ((hW i).trans (by omega : d ≤ 2*d))
    (show 2*d ≤ {x | c x = i}.ncard by rw [base_sizes hM hr (hc i)]; omega)
  have hR := padding_bound hι R (fun _ ↦ Set.toFinite _) hsize
  obtain ⟨φ,hφ⟩ := Seed.blocks hι (show 0 < 2*d by omega) (show 0 < 4 by decide) (by omega)
  obtain ⟨F,D,h,hsp⟩ := Seed.choiceEx hM hr hc φ (⋃ i, R i) d q
  choose B hba hwb hup hlift using fun i ↦ fill_lift hM hr (hc i) (h.row i)
    (h.base i) (h.high i) (hW i) (hwr i) (hra i) (hsize i)
  let S : LiftBatch M (2*d) ι := ⟨φ,F,B,hM,h.common,fun j ↦ (hφ j).1,hlift⟩
  refine ⟨⟨S,fun j ↦ ignored c φ D j ∪ (⋃ i, R i),hba,
    fun x hx ↦ hwb (c x) ⟨hx,rfl⟩,?_,?_,h.closed,hsp,
    fun j ↦ ?_⟩⟩
  · intro i j x hx
    rcases hup i hx with hD | hR
    · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,hD⟩))
    · exact Or.inr (Set.mem_iUnion.mpr ⟨i,hR⟩)
  · intro i j hij x hx
    exact Or.inl (Or.inr ((congrArg φ (show c x = i from hx)).trans hij))

  · have hu := Seed.cover_estimate hι hα hM hr hc h j
    nlinarith only [hu,hR,hq,Nat.mul_le_mul_right n hbig,
      Nat.mul_le_mul_right n (hφ j).2,sq_nonneg n]

theorem ShortCover.batches (hW : ShortCover M c W n d)
    (hd : 0 < d) (hbig : 100000*d ≤ n) (hι : Fintype.card ι = n)
    (hα : Fintype.card α = n^2) (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    Nonempty (MarkedBatch M c W n d) := by
  refine marked_batches _ ?_ hW.bound hd hbig hι hα hM hr hc
  rw [sq,show 5*d*(1001*n) = 5005*d*n by ring]
  exact Nat.mul_le_mul_right n (by omega)

end Rota.Girth
