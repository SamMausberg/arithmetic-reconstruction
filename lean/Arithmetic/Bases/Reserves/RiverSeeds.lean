import Arithmetic.Bases.LabelledGirth.RotaGirthSeeds
import Arithmetic.Bases.LabelledGirth.RotaGirthPlanted

/-! # Quantitative seeds for the request lists -/
noncomputable section
namespace Rota.Girth.River
open Set Matroid
open scoped Classical

variable {ι : Type*} [Fintype ι]

private theorem split_aux {k : ℕ} (hk : 0 < k) (m : ℕ)
    (X : Set ι) (hcard : X.ncard = m) (hm : k ≤ m) :
    ∃ φ : ι → ι, ∀ j ∈ X, φ j ∈ X ∧
      k ≤ {i | i ∈ X ∧ φ i = φ j}.ncard ∧
      {i | i ∈ X ∧ φ i = φ j}.ncard < 2 * k := by
  induction m using Nat.strong_induction_on generalizing X with
  | h m ih =>
    by_cases hlast : m < 2 * k
    · obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite X)).mp (by omega)
      refine ⟨fun _ ↦ r, fun j _ ↦ ⟨hr, ?_⟩⟩
      simpa [hcard] using And.intro hm hlast
    obtain ⟨T, hTX, hT⟩ := Set.exists_subset_card_eq (show k ≤ X.ncard by omega)
    obtain ⟨r, hr⟩ := (Set.ncard_pos (Set.toFinite T)).mp (by omega)
    have hdiff := Set.ncard_diff_add_ncard_of_subset hTX
    obtain ⟨ψ, hψ⟩ := ih (X \ T).ncard (by omega) (X \ T) rfl (by omega)
    let φ : ι → ι := fun i ↦ if i ∈ T then r else ψ i
    have hne : ∀ i ∈ X \ T, ψ i ≠ r :=
      fun i hi he ↦ (hψ i hi).1.2 (he.symm ▸ hr)
    refine ⟨φ, ?_⟩
    intro j hj
    by_cases hjT : j ∈ T
    · have he : {i | i ∈ X ∧ φ i = φ j} = T := by
        ext i
        change i ∈ X ∧ φ i = φ j ↔ i ∈ T
        constructor
        · rintro ⟨hi, hij⟩
          by_contra hn
          exact hne i ⟨hi, hn⟩ (by simpa [φ, hn, hjT] using hij)
        · exact fun hi ↦ ⟨hTX hi, by simp [φ, hi, hjT]⟩
      rw [he, hT]
      exact ⟨by simpa [φ, hjT] using hTX hr, by omega, by omega⟩
    have hj' : j ∈ X \ T := ⟨hj, hjT⟩
    have he : {i | i ∈ X ∧ φ i = φ j} = {i | i ∈ X \ T ∧ ψ i = ψ j} := by
      ext i
      change i ∈ X ∧ φ i = φ j ↔ i ∈ X \ T ∧ ψ i = ψ j
      constructor
      · rintro ⟨hi, hij⟩
        have hiT : i ∉ T := fun h ↦ hne j hj' (by simpa [φ, h, hjT] using hij.symm)
        exact ⟨⟨hi, hiT⟩, by simpa [φ, hiT, hjT] using hij⟩
      · rintro ⟨hi, hij⟩
        exact ⟨hi.1, by simpa [φ, hi.2, hjT] using hij⟩
    rw [he]
    exact ⟨by simpa [φ, hjT] using (hψ j hj').1.1, (hψ j hj').2⟩


variable {α : Type*} [Fintype α] {n d : ℕ} {M : Matroid α} {c : α → ι}

theorem seeds (hd : 0 < d) (hbig : 64*d ≤ n) (hι : Fintype.card ι = n)
    (hα : Fintype.card α = n^2) (hM : M.E = univ) (hr : rk M univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    ∃ S : Seeds n d 0 (28*n) M c, ∀ j, (27*d+1)*n ≤ (S.F j \ ignored c S.block S.D j).ncard := by
  have hcard : (univ : Set ι).ncard = n := by rw [ncard_univ,Nat.card_eq_fintype_card,hι]
  obtain ⟨φ,hφ⟩ := split_aux (by omega : 0 < 4*d) n univ hcard (by omega)
  have hw (j : ι) : 4*d ≤ {i | φ i = φ j}.ncard ∧ {i | φ i = φ j}.ncard < 8*d := by
    simpa [← Nat.mul_assoc] using (hφ j (mem_univ _)).2
  obtain ⟨F,D,h,hsp⟩ := Seed.choice hM hr hc φ d (28*n)
  refine ⟨⟨φ,F,D,fun j ↦ (hw j).1,h.common,h.closed,h.high,
    fun j ↦ Seed.quotient_rank hM hr _,h.row,h.base,hsp,fun _ ↦ by simp⟩,?_⟩
  intro j
  have ht := Seed.cover_estimate hι hα hM hr hc h j
  simp only [union_empty,ncard_empty,Nat.add_zero] at ht
  change (27*d+1)*n ≤ (F j \ ignored c φ D j).ncard
  nlinarith only [ht,Nat.mul_le_mul_right n (hw j).2,Nat.mul_le_mul_right n hbig]

theorem planting (hd : 0 < d) (hbig : 64*d ≤ n) (hι : Fintype.card ι = n)
    (hα : Fintype.card α = n^2) (hM : M.E = univ) (hr : rk M univ = n)
    (hc : ∀ i, M.IsBase {x | c x = i}) :
    ∃ D : PlantedData n d 0 (28*n) M c, ∀ j, (27*d+1)*n ≤ (D.F j \ D.Z j).ncard := by
  obtain ⟨S,hs⟩ := seeds hd hbig hι hα hM hr hc
  have hr' (i : ι) : (fiber c i).ncard = Fintype.card ι :=
    (base_sizes hM hr (hc i)).trans hι.symm
  obtain ⟨g,hg,hd,hQ⟩ := S.pack
  obtain ⟨A,hA,hgA⟩ := layout_prescribed hr' S.row g hg
  let P (i j : ι) := ∃ z : S.D i, g i z = j
  have hf (j : ι) : (M.contract (S.F j)).IsBase {x | ∃ i, P i j ∧ A i j = x} := by
    convert hQ j using 1
    ext x
    constructor
    · rintro ⟨i,⟨z,rfl⟩,rfl⟩
      exact ⟨i,z,rfl,(hgA i z).symm⟩
    · rintro ⟨i,z,rfl,rfl⟩
      exact ⟨i,⟨z,rfl⟩,hgA i z⟩
  refine ⟨⟨S.F,ignored c S.block S.D,A,P,S.closed,S.high,S.spread,S.size,
    hA,?_,hf,?_,?_⟩,hs⟩
  · intro j
    have hq := (hf j).encard_eq_eRank.trans (S.qrank j)
    have h : {x | ∃ i, P i j ∧ A i j = x}.ncard = n - rk M (S.F j) := by
      rw [Set.ncard_def,hq,ENat.toNat_coe]
    have h' : Set.InjOn (fun i => A i j) {i | P i j} :=
      fun i _ i' _ h => (hA.2 i j).symm.trans ((congrArg c h).trans (hA.2 i' j))
    rw [← Set.ncard_image_of_injOn h']
    change {x | ∃ i, P i j ∧ A i j = x}.ncard ≤ d
    have hh := S.high j
    omega
  · rintro i _ ⟨x,rfl⟩ j
    rw [hgA]
    exact Or.inl (Set.mem_iUnion.mpr ⟨i,x.property⟩)
  · rintro i _ ⟨x,rfl⟩ y hy
    exact Or.inr (show S.block (c y) = S.block (g i x) by rw [hy,hd i x])

end Rota.Girth.River
