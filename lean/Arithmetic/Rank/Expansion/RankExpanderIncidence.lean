import Arithmetic.Rank.Expansion.RankExpanderMoment

/-!
A rank gap for directed operators. The endomorphism being tested only
needs to respect the imbalance operator. The correction belongs to
the simultaneous commutant of every operator and every adjoint.
-/

noncomputable section
namespace RankExpander
open Finset Module
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable [Fintype ι] [Nonempty ι] {U : ι → End ℂ V} {m κ : ℝ}

theorem directed_expansion (hb : RowBound U m) (hk : 0 < κ) (hg : Gap (closedTuple U) κ)
    (X Y : Submodule ℂ V) (hxy : X ≤ Y) (hu : ∀ i x, x ∈ X → U i x ∈ Y)
    (ht : ∀ S : End ℂ V, Function.Injective S → Central U S → tr (proj (X.map S) * moment U) = 0) :
    ∃ Z, Stable U Z ∧ κ * Fintype.card ι * (distance X Z : ℝ) ≤
      m * ((finrank ℂ Y : ℝ) - finrank ℂ X) := by
  have hh : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hp := mul_pos hk hh
  suffices ∃ Z, Stable U Z ∧ (distance X Z : ℝ) ≤
      m * ((finrank ℂ Y : ℝ) - finrank ℂ X) / (κ * Fintype.card ι) by
    obtain ⟨Z,hZ,hd⟩ := this
    exact ⟨Z,hZ,by rw [mul_comm]; exact (le_div_iff₀ hp).mp hd⟩
  apply orbit_round
  intro L S hs
  obtain ⟨A,ha,hc,he⟩ := hg.closed_projection hk (X.map S)
  obtain ⟨Z,hZ,hr⟩ := round_selfadjoint ha hc (X.map S)
  refine ⟨Z,hZ,(le_div_iff₀ hp).mpr ?_⟩
  have hu' : ∀ i x, x ∈ X.map S → U i x ∈ Y.map S := by
    rintro i _ ⟨x,hx,rfl⟩
    exact ⟨U i x,hu i x hx,DFunLike.congr_fun (hs.central i).1.eq _⟩
  have hq := energy_leakage (Y := Y.map S) (Submodule.map_mono hxy) hu'
    (ht S hs.injective hs.central) hb
  rw [← (X.equivMapOfInjective S hs.injective).finrank_eq,
    ← (Y.equivMapOfInjective S hs.injective).finrank_eq] at hq
  linarith only [he,hq,mul_le_mul_of_nonneg_right hr hp.le]

theorem directed_image (hb : RowBound U m) (hm : 0 ≤ m) (hk : 0 < κ)
    (hg : Gap (closedTuple U) κ) {A : End ℂ V} (ha : Commute A (moment U))
    (M : Submodule ℂ V) (hM : ∀ i x, A (U i x) - U i (A x) ∈ M) :
    ∃ B : End ℂ V, Central U B ∧
      κ * Fintype.card ι * (rk (A-B) : ℝ) ≤ m * finrank ℂ M := by
  let X := asGraph A
  let N : Submodule ℂ (Double V) := M.map (LinearMap.inr ℂ V V)
  let Y := X ⊔ N
  have hu : ∀ i x, x ∈ X → doubled U i x ∈ Y := by
    intro i x hx
    change x.snd = A x.fst at hx
    let y : Double V := WithLp.toLp 2 (U i x.fst,A (U i x.fst))
    let z := U i (A x.fst) - A (U i x.fst)
    have hz : z ∈ M := by simpa [z] using M.neg_mem (hM i x.fst)
    refine Submodule.mem_sup.mpr ⟨y,rfl,_,⟨z,hz,rfl⟩,?_⟩
    change (U i x.fst + 0,A (U i x.fst) + (U i (A x.fst) - A (U i x.fst))) =
      (U i x.fst,U i x.snd)
    rw [hx,add_zero,add_sub_cancel]
  have hdim : (finrank ℂ Y : ℝ) - finrank ℂ X ≤ finrank ℂ M := by
    have hn : finrank ℂ N = finrank ℂ M :=
      (M.equivMapOfInjective (LinearMap.inr ℂ V V) LinearMap.inr_injective).finrank_eq.symm
    have he : finrank ℂ Y ≤ finrank ℂ X + finrank ℂ N :=
      Submodule.finrank_add_le_finrank_add_finrank _ _
    rw [hn] at he
    rw [sub_le_iff_le_add,add_comm]
    exact_mod_cast he
  have hd : Gap (closedTuple (doubled U)) κ := by rw [closed_double]; exact hg.double
  obtain ⟨Z,hZ,hr⟩ := directed_expansion hb.double hk hd X Y le_sup_left hu
    (fun _ hs hc => graph_moment ha hs hc)
  have hZ' : Stable (doubled (closedTuple U)) Z := by
    rw [← closed_double]
    intro i x hx
    cases i with
    | inl i => exact hZ i x hx
    | inr i =>
      change ((doubled U i).adjoint x ∈ Z ∧ (doubled U i).adjoint.adjoint x ∈ Z)
      rw [LinearMap.adjoint_adjoint]
      exact (hZ i x hx).symm
  obtain ⟨B,hB,hsel⟩ := select_relation hZ'
  refine ⟨B,fun i => ⟨hB (.inl i),hB (.inr i)⟩,?_⟩
  have hd' : (rk (A-B) : ℝ) ≤ distance X Z := by exact_mod_cast relation_rank hsel A
  exact (mul_le_mul_of_nonneg_left hd' (by positivity)).trans
    (hr.trans (mul_le_mul_of_nonneg_left hdim hm))

theorem directed_rank (hb : RowBound U m) (hm : 0 ≤ m) (hk : 0 < κ)
    (hg : Gap (closedTuple U) κ) {A : End ℂ V} (ha : Commute A (moment U)) :
    ∃ B : End ℂ V, Central U B ∧
      κ * Fintype.card ι * (rk (A-B) : ℝ) ≤ m * finrank ℂ (jointRange U A) := by
  apply directed_image hb hm hk hg ha
  intro i x
  exact (le_iSup (fun j => LinearMap.range (A * U j - U j * A)) i :
    LinearMap.range (A * U i - U i * A) ≤ jointRange U A) ⟨x,rfl⟩

end RankExpander
