import Arithmetic.Bases.LabelledGirth.RotaGirthPowerDef
import Arithmetic.Bases.LabelledGirth.RotaGirthPlantDef

/-!
# Using planted quotients against the deterministic local obstruction

If a solution fails then the exterior of the deficient column's span has at
least `p` usable labels. The fixed-row flat and one auxiliary flat together
bound that same exterior above. Their rank deficits are multiplied by `p`
a second time, giving a quadratic inequality.
-/
noncomputable section
namespace Rota.Girth
namespace Power

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d a p : ℕ}
    {M : Matroid α} {c : α → ι} {F Z H K G : Set α}

lemma submodular (M : Matroid α) (F K : Set α) :
    rk M (F ∩ K) + rk M (F ∪ K) ≤ rk M F + rk M K := by
  have h := ENat.toNat_le_toNat (M.eRk_submod F K)
    (show M.eRk F + M.eRk K ≠ ⊤ by
      rw [← ENat.coe_toNat (rk_finite M F), ← ENat.coe_toNat (rk_finite M K), ← Nat.cast_add]
      exact ENat.coe_ne_top _)
  rw [ENat.toNat_add (rk_finite M _) (rk_finite M _),
    ENat.toNat_add (rk_finite M _) (rk_finite M _)] at h
  exact h

omit [Fintype α] [Fintype ι] in
lemma usable (D : PlantedData n d a p M c) (j : ι) :
    D.F j \ D.Z j ⊆ movable D.A D.P j := by
  intro x hx
  obtain ⟨⟨i,k⟩, rfl⟩ := D.layout.1.2 x
  exact ⟨i,k,rfl,fun h ↦ hx.2 (D.forbidden i j h _ (D.layout.2 i k)),
    fun h ↦ hx.2 (D.labelled i k h j)⟩

omit [Fintype α] [Fintype ι] in
lemma spanning (hM : M.E = Set.univ) (hr : rk M Set.univ = n)
    (D : PlantedData n d a p M c) (j : ι) (hK : ∀ i, D.P i j → D.A i j ∈ K) :
    rk M (D.F j ∪ K) = n := by
  let B := {x | ∃ i, D.P i j ∧ D.A i j = x}
  have hB : B ⊆ K := by
    rintro _ ⟨i,hi,rfl⟩
    exact hK i hi
  have hsp : M.Spanning (B ∪ D.F j) :=
    ((Matroid.contract_spanning_iff (by simp [hM] : D.F j ⊆ M.E)).mp
      (D.planted j).spanning).1
  have he : M.closure (D.F j ∪ K) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← hM, ← hsp.closure_eq]
    exact M.closure_mono (Set.union_subset (hB.trans Set.subset_union_right) Set.subset_union_left)
  rw [← rk_closure, he, hr]

lemma high_inter (hg : HighGirth M n d)
    (hsize : n + 49 * d * n ≤ (F \ Z).ncard)
    (hG : (Set.univ \ G).ncard ≤ 49 * d * n) :
    n - d ≤ rk M (F ∩ G) := by
  have hcov : F \ Z ⊆ (F ∩ G) ∪ (Set.univ \ G) := by
    intro x hx
    by_cases h : x ∈ G
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨Set.mem_univ _,h⟩
  have hc := (Set.ncard_le_ncard hcov).trans (Set.ncard_union_le _ _)
  obtain ⟨U,hU,hu⟩ := Set.exists_subset_card_eq (show n-d ≤ (F ∩ G).ncard by omega)
  rw [← hu, ← rk_of_indep (hg U hu.le)]
  exact rk_mono M hU

lemma spread_inter (hM : M.E = Set.univ) (hg : HighGirth M n d)
    (hF : Closed M F) (hsp : Spread M F Z n d p)
    (hsize : n + 49 * d * n ≤ (F \ Z).ncard)
    (hcl : Closed M G) (hG : (Set.univ \ G).ncard ≤ 49 * d * n)
    {w : ℕ} (hw : rk M (F ∩ G) + w ≤ rk M F) :
    p * w ≤ ((F \ G) \ Z).ncard := by
  have h := hsp (F ∩ G) Set.inter_subset_left (closed_inter hM hF hcl)
    (high_inter hg hsize hG)
  have hsub : (F \ (F ∩ G)) \ Z ⊆ (F \ G) \ Z :=
    fun _ hx ↦ ⟨⟨hx.1.1, fun hg ↦ hx.1.2 ⟨hx.1.1,hg⟩⟩,hx.2⟩
  exact ((Nat.mul_le_mul_left p (by omega : w ≤ rk M F - rk M (F ∩ G))).trans h).trans
    (Set.ncard_le_ncard hsub)

lemma gap_bound (hM : M.E = Set.univ) (hg : HighGirth M n d)
    (hF : Closed M F) (hsp : Spread M F Z n d p)
    (hsize : n + 49 * d * n ≤ (F \ Z).ncard)
    (hcl : Closed M G) (hG : (Set.univ \ G).ncard ≤ 49 * d * n)
    {w : ℕ} (hw : rk M (F ∩ G) + w ≤ rk M F) :
    p * w ≤ (Set.univ \ G).ncard :=
  (spread_inter hM hg hF hsp hsize hcl hG hw).trans
    (Set.ncard_le_ncard (fun _ hx ↦ ⟨Set.mem_univ _, hx.1.2⟩))

omit [Fintype ι] in
lemma combine (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (D : PlantedData n d a p M c) (j : ι)
    (hsize : n + 49 * d * n ≤ (D.F j \ D.Z j).ncard) {u w : ℕ}
    (hH : Closed M H) (hrH : rk M H < n)
    (hK : Closed M K) (hKH : K ⊆ H) (hrK : rk M K + u < n)
    (hcK : (Set.univ \ K).ncard ≤ 14 * d * n)
    (hfr : ∀ i, D.P i j → D.A i j ∈ K)
    (hG : Closed M G) (hcG : (Set.univ \ G).ncard ≤ 49 * d * n)
    (hrG : rk M (D.F j ∩ G) + w ≤ rk M (D.F j))
    (hm : ((movable D.A D.P j ∩ D.F j) \ H).ncard ≤ (u + w) * n) :
    p^2 ≤ 63 * d * n^2 := by
  have hK' : (Set.univ \ K).ncard ≤ 49 * d * n :=
    hcK.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have hH' : (Set.univ \ H).ncard ≤ 49 * d * n :=
    (Set.ncard_le_ncard (Set.diff_subset_diff_right hKH)).trans hK'
  have hu : p * u ≤ 14 * d * n := by
    apply le_trans _ hcK
    apply gap_bound hM hg (D.closed j) (D.spread j) hsize hK hK'
    have hs := submodular M (D.F j) K
    rw [spanning hM hr D j hfr] at hs
    omega
  have hw : p * w ≤ 49 * d * n :=
    (gap_bound hM hg (D.closed j) (D.spread j) hsize hG hcG hrG).trans hcG
  have hy : p ≤ (u + w) * n := by
    have hs := submodular M (D.F j) H
    rw [spanning hM hr D j (fun i hi ↦ hKH (hfr i hi))] at hs
    have hx := spread_inter hM hg (D.closed j) (D.spread j) hsize hH hH'
      (w := 1) (by omega)
    rw [Nat.mul_one] at hx
    refine (hx.trans (Set.ncard_le_ncard ?_)).trans hm
    exact fun _ hx ↦ ⟨⟨usable D j ⟨hx.1.1,hx.2⟩,hx.1.1⟩,hx.1.2⟩
  calc
    p^2 = p*p := sq p
    _ ≤ p * ((u+w)*n) := Nat.mul_le_mul_left _ hy
    _ = (p*u+p*w)*n := by ring
    _ ≤ (14*d*n+49*d*n)*n := Nat.mul_le_mul_right n (Nat.add_le_add hu hw)
    _ = _ := by ring

end Power

variable {α ι : Type*} [Fintype α] [Fintype ι] {n d a p : ℕ} {M : Matroid α} {c : α → ι}

theorem power_of_plant (hlocal : PowerLocal α ι)
    (hd : 0 < d) (hbig : 100000*d ≤ n)
    (hι : Fintype.card ι = n) (hα : Fintype.card α = n^2)
    (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (hg : HighGirth M n d)
    (D : PlantedData n d a p M c)
    (hsize : ∀ j, n + 49 * d * n ≤ (D.F j \ D.Z j).ncard)
    (hp : 63 * d * n^2 < p^2) : Solved M c := by
  by_contra hno
  obtain ⟨j,H,K,u,hH,hrH,hK,hKH,hrK,hcK,hfr,aux⟩ :=
    hlocal n d M c D.A D.P hd hbig hι hα hM hr hg D.layout D.thin hno
  obtain ⟨G,w,hG,hcG,hrG,hm⟩ := aux (D.F j) (D.closed j)
  exact hp.not_ge (Power.combine hM hr hg D j (hsize j) hH hrH hK hKH hrK hcK hfr
    hG hcG hrG hm)

end Rota.Girth
