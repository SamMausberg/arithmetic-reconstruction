import Arithmetic.Bases.LabelledGirth.RotaGirthReachDef

/-!
# Intersecting ordered witness flats

Work at one column and one time. Add the witnesses in increasing height.
An entry of height at least the current height is still present until its
own witness is added. Each addition therefore cuts the rank by at least one.
-/
noncomputable section
open scoped Classical
namespace Rota.Girth
namespace ReachData

variable {α ι : Type*} {n d T t : ℕ} {M : Matroid α} {c : α → ι}
    {A : ι → ι → α} {P : ι → ι → Prop} (R : ReachData n d T M c A P)

def bonus (j : ι) : ℕ := if j = R.root then 1 else 0

def load (t : ℕ) (j : ι) := (R.W t j).ncard + R.bonus j

lemma load_bound (hd : 0 < d) (ht : t ≤ T) (j : ι) : R.load t j ≤ 10*d := by
  have := R.bound t ht j
  unfold load bonus
  split <;> omega

lemma start_pos : 1 ≤ R.load 0 R.root := by simp [load, bonus]

/-- Data preserved while intersecting the witnesses at a column. -/
structure Trace (t : ℕ) (j : ι) (S : Set ι) (Y : Set α) (E : Set ι) : Prop where
  closed : Closed M Y
  rank : rk M Y + (S.ncard + R.bonus j) ≤ n
  planted : ∀ i, P i j → R.X i j ∈ Y
  present : ∀ i ∈ R.W t j \ S, R.X i j ∈ Y
  budget : E.ncard ≤ 2^(T+3) * (S.ncard + R.bonus j)
  cover : ∀ i l, R.X i l ∉ Y → ¬ P i l → ¬ P i j →
    l ∈ E ∨ i ∈ R.W (t+1) j ∨ i ∈ R.W (t+1) l

private lemma trace_empty (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (ht : t < T)
    (j : ι) : ∃ Y E, R.Trace t j ∅ Y E := by
  by_cases hj : j = R.root
  · subst j
    obtain ⟨H,hH,hR,hx,E,hE,hcov⟩ := R.start t ht
    exact ⟨H,E,hH,by simpa [bonus] using hR,fun i _ ↦ hx i,fun i _ ↦ hx i,
      by simpa [bonus] using hE,hcov⟩
  · refine ⟨Set.univ,∅,?_,?_,fun _ _ ↦ Set.mem_univ _,fun _ _ ↦ Set.mem_univ _,
      by simp,fun _ _ h ↦ (h (Set.mem_univ _)).elim⟩
    · unfold Closed
      rw [← hM, M.closure_ground]
    · simp [hr, bonus, hj]

variable [Fintype α] [Fintype ι]

private lemma trace_aux (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (ht : t < T)
    (j : ι) (m : ℕ) (S : Set ι) (hm : S.ncard = m) (hs : S ⊆ R.W t j)
    (ho : ∀ i ∈ R.W t j \ S, ∀ k ∈ S, R.height t j k ≤ R.height t j i) :
    ∃ Y E, R.Trace t j S Y E := by
  induction m generalizing S with
  | zero =>
    have he : S = ∅ := Set.eq_empty_of_forall_notMem fun i hi ↦
      (Nat.ne_of_gt ((Set.ncard_pos (Set.toFinite S)).mpr ⟨i,hi⟩)) hm
    exact he ▸ R.trace_empty hM hr ht j
  | succ m ih =>
    have hne : S.Nonempty := (Set.ncard_pos (Set.toFinite S)).mp (by omega)
    obtain ⟨k,hk,hmax⟩ := Set.exists_max_image S (R.height t j) (Set.toFinite _) hne
    let U := S \ {k}
    have hu : U.ncard = m := by
      rw [show U = S \ {k} from rfl, Set.ncard_diff_singleton_of_mem hk, hm]
      omega
    have hou : ∀ i ∈ R.W t j \ U, ∀ l ∈ U, R.height t j l ≤ R.height t j i := by
      intro i hi l hl
      by_cases hik : i = k
      · subst i
        exact hmax l hl.1
      exact ho i ⟨hi.1,fun h ↦ hi.2 ⟨h,hik⟩⟩ l hl.1
    obtain ⟨Y,E,hY⟩ := ih U hu (Set.diff_subset.trans hs) hou
    obtain ⟨H,hH,hx,hp,hlater,B,hB,hcov⟩ := R.step t ht j k (hs hk)
    have hclosed := closed_inter hM hY.closed hH
    have hy := hY.present k ⟨hs hk, fun h ↦ h.2 rfl⟩
    have hrank := rk_strict_of_closed hM hclosed
      (show Y ∩ H ⊂ Y from ⟨Set.inter_subset_left, fun h ↦ hx (h hy).2⟩)
    refine ⟨Y ∩ H,E ∪ B,hclosed,?_,fun i hi ↦ ⟨hY.planted i hi,hp i hi⟩,?_,?_,?_⟩
    · have := hY.rank
      omega
    · intro i hi
      refine ⟨hY.present i ⟨hi.1,fun h ↦ hi.2 h.1⟩,?_⟩
      by_contra hn
      exact (ho i hi k hk).not_gt (hlater i (fun he ↦ hi.2 (he.symm ▸ hk)) hn).2
    · apply (Set.ncard_union_le _ _).trans
      apply (Nat.add_le_add hY.budget hB).trans
      rw [show S.ncard + R.bonus j = U.ncard + R.bonus j + 1 by omega, Nat.mul_add _ _ 1,
        Nat.mul_one]
    · intro i l hn hfl hfj
      by_cases hi : R.X i l ∈ Y
      · exact (hcov i l (fun h ↦ hn ⟨hi,h⟩) hfl hfj).imp_left (fun h ↦ Or.inr h)
      exact (hY.cover i l hi hfl hfj).imp_left (fun h ↦ Or.inl h)

lemma trace (hM : M.E = Set.univ) (hr : rk M Set.univ = n) (ht : t < T)
    (j : ι) : ∃ Y E, R.Trace t j (R.W t j) Y E :=
  R.trace_aux hM hr ht j _ _ rfl Set.Subset.rfl
    (fun _ hi ↦ (hi.2 hi.1).elim)

end ReachData
end Rota.Girth
