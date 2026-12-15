import Arithmetic.Bases.Exchanges.RotaTreeData
import Arithmetic.Bases.LabelledGirth.RotaGirthPowerEnd

/-!
# The number of independent demands from one column
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

def meet (M : Matroid α) (X : ι → ι → α) (j : ι) (K : Set (Option ι)) : Set α :=
  {x | ∀ o ∈ K, x ∈ screen M X j o}

variable {K : Set (Option ι)}

lemma meet_empty (M : Matroid α) (X : ι → ι → α) (j : ι) :
    meet M X j ∅ = univ := by ext x; simp [meet]

lemma meet_singleton (M : Matroid α) (X : ι → ι → α) (j : ι) (o : Option ι) :
    meet M X j {o} = screen M X j o := by ext x; simp [meet]

lemma meet_closed (hM : M.E = univ) : Closed M (meet M X j K) := by
  refine Subset.antisymm ?_ (M.subset_closure _ (by simp [hM]))
  intro x hx o ho
  have hs : meet M X j K ⊆ screen M X j o := fun _ hu => hu o ho
  have h := M.closure_mono hs hx
  cases o <;> simp only [screen,face,Matroid.closure_closure] at h ⊢ <;> exact h

lemma mem_meet (hM : M.E = univ) (hX : Layout c X) (ha : some i ∉ K) :
    X i j ∈ meet M X j K := by
  intro o ho
  cases o with
  | none => exact M.mem_closure_of_mem (mem_col _ _ _) (by simp [hM])
  | some k =>
    have hik : i ≠ k := by rintro rfl; contradiction
    exact M.mem_closure_of_mem (mem_rest hX hik j) (by simp [hM])

variable [Fintype α] [Fintype ι]

lemma defect_rank (hM : M.E = univ) (hr : rk M univ = n) (hX : Layout c X)
    (hi : Fintype.card ι = n) (hd : ¬ M.IsBase (col X j)) : rk M (col X j) < n := by
  have hcard : (col X j).ncard = n := by
    rw [col, Set.ncard_range_of_injective (layout_inj hX j),Nat.card_eq_fintype_card,hi]
  have hc : (n : ℕ∞) = (col X j).encard := by
    rw [← hcard]; exact (Set.toFinite _).cast_ncard_eq
  by_contra! hge
  have hle : (n : ℕ∞) ≤ M.eRk (col X j) := by rw [← eRk_cast]; exact_mod_cast hge
  have hind : M.Indep (col X j) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite (Set.toFinite _)).mpr
      (le_antisymm (M.eRk_le_encard _) (hc ▸ hle))
  apply hd
  apply hind.isBase_of_eRk_ge (Set.toFinite _)
  rw [M.eRank_def,hM,← eRk_cast,hr]
  exact hle

lemma meet_rank (hM : M.E = univ) (hr : rk M univ = n) (hX : Layout c X)
    (hi : Fintype.card ι = n) (hK : K ⊆ {o | flag M X P n j o}) :
    rk M (meet M X j K) + K.ncard ≤ n := by
  generalize hm : K.ncard = m
  induction m generalizing K with
  | zero =>
    exact (rk_mono M (Set.subset_univ _)).trans_eq hr
  | succ m ih =>
    by_cases hex : ∃ i, some i ∈ K
    · obtain ⟨i,hiK⟩ := hex
      let D := K \ {some i}
      have hD : D.ncard = m := by
        unfold D
        rw [Set.ncard_diff_singleton_of_mem hiK,hm,Nat.succ_sub_one]
      have h₁ := ih (K:=D) (Set.diff_subset.trans hK) hD
      have h₂ : meet M X j K ⊂ meet M X j D := by
        refine ⟨fun x hx o ho => hx o ho.1,?_⟩
        intro hsub
        have ha : X i j ∈ meet M X j D := mem_meet hM hX (fun h => h.2 rfl)
        exact (hK hiK).1.2 (hsub ha _ hiK)
      have := rk_strict_of_closed hM (meet_closed hM) h₂
      omega
    · have hne : K.Nonempty := (Set.ncard_pos (Set.toFinite K)).mp (by omega)
      have he : K = {none} := by
        refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne,?_⟩
        rintro (_|i) hi
        · rfl
        exact (hex ⟨i,hi⟩).elim
      have hd : ¬ M.IsBase (col X j) := (hK (show none ∈ K by simp [he])).1
      have hh := defect_rank hM hr hX hi hd
      rw [he,Set.ncard_singleton] at hm
      rw [he,meet_singleton,screen,rk_closure]
      omega

end Rota.Girth.Pivot
