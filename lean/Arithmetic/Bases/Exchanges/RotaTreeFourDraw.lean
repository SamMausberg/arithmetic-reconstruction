import Arithmetic.Bases.Exchanges.RotaTreeFourJoin

/-!
# Finite uniform draws on the three levels of options
-/
noncomputable section
open scoped Classical
namespace Rota.Girth.Four
open Finset Tree
variable {ι β : Type*} [Fintype ι] [Fintype β] {D : Forest ι} {n : ℕ}
    {Flag : ι → Option ι → Prop} {L : ι → Option ι → Set (ι × ι)} {R : Routes ι}

private lemma bit_card (S : Set β) : ∑ x, bit (x ∈ S) = (S.ncard : ℝ) := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  simp [bit]

/-- A default element only affects off-support choices. -/
def pick (x₀ : β) (S : Set β) : Law β :=
  if hs : 0 < S.ncard then
    { mass := fun z ↦ (S.ncard : ℝ)⁻¹ * bit (z ∈ S)
      nonneg := fun z ↦ mul_nonneg (by positivity) (bit_nonneg _)
      total := by
        rw [← mul_sum, bit_card]
        exact inv_mul_cancel₀ (by positivity) }
  else pointLaw x₀

lemma pick_scaled (x₀ : β) (S : Set β) (hs : 0 < S.ncard) (g : β → ℝ) :
    (S.ncard : ℝ) * (pick x₀ S).avg g = ∑ z, if z ∈ S then g z else 0 := by
  rw [Law.avg, mul_sum, pick, dif_pos hs]
  refine sum_congr rfl fun z _ ↦ ?_
  change (S.ncard : ℝ) * ((S.ncard : ℝ)⁻¹ * bit (z ∈ S) * g z) = _
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  by_cases hz : z ∈ S <;> simp [hz]

lemma pick_mono (x₀ : β) (S : Set β) (hs : 0 < S.ncard) {f g : β → ℝ}
    (h : ∀ z ∈ S, f z ≤ g z) : (pick x₀ S).avg f ≤ (pick x₀ S).avg g := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.ncard by positivity)
  rw [pick_scaled _ _ hs, pick_scaled _ _ hs]
  refine sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ S
  · simpa [hz] using h z hz
  · simp [hz]

lemma pick_limit (x₀ : β) (S : Set β) (hn : 0 < n) (hs : n ≤ 4*S.ncard)
    (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (pick x₀ S).avg g ≤ (4/(n:ℝ)) * ∑ z, g z := by
  have hs' : 0 < S.ncard := by omega
  have he : (S.ncard : ℝ) * (pick x₀ S).avg g ≤ ∑ z, g z := by
    rw [pick_scaled _ _ hs']
    apply sum_le_sum
    intro z _
    split
    · exact le_rfl
    · exact hg z
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  have hns : (n:ℝ) ≤ 4 * S.ncard := by exact_mod_cast hs
  linarith only [he,mul_le_mul_of_nonneg_left hns (avg_nonneg (pick x₀ S) hg)]

lemma pick_inj_limit (x₀ : β) (S : Set β) (hn : 0 < n) (hs : n ≤ 4*S.ncard)
    (g : β → ℝ) (hg : ∀ x, 0 ≤ g x) (u : β → β) (hu : Set.InjOn u S) :
    (pick x₀ S).avg (fun z ↦ g (u z)) ≤ (4/(n:ℝ)) * ∑ z, g z := by
  have hs' : 0 < S.ncard := by omega
  have he : (S.ncard : ℝ) * (pick x₀ S).avg (fun z ↦ g (u z)) ≤ ∑ z, g z := by
    rw [pick_scaled _ _ hs', ← sum_filter]
    have hi : Set.InjOn u ↑(univ.filter (fun z ↦ z ∈ S)) := by simpa using hu
    rw [← sum_image hi]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ ↦ hg i)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < n)]
  have hns : (n:ℝ) ≤ 4 * S.ncard := by exact_mod_cast hs
  have he' := avg_nonneg (pick x₀ S) (f := fun z ↦ g (u z)) (fun z ↦ hg _)
  linarith only [he,mul_le_mul_of_nonneg_left hns he']

def usable (S : Set (ι × ι)) (r t : ι) : Set (ι × ι) :=
  {z | z ∈ S ∧ z.1 ≠ r ∧ z.1 ≠ t}

lemma usable_many (F : Fan n Flag L R) (hι : Fintype.card ι = n) {j : ι} {k : Option ι}
    (hk : Flag j k) (r t : ι) : 1000000*n ≤ (usable (L j k) r t).ncard := by
  let row (i : ι) := (fun l ↦ (i,l)) '' (Set.univ : Set ι)
  have hr (i : ι) : (row i).ncard ≤ n := by
    refine le_trans (Set.ncard_image_le) ?_
    rw [Set.ncard_univ,Nat.card_eq_fintype_card,hι]
  have hs : L j k ⊆ usable (L j k) r t ∪ (row r ∪ row t) := by
    rintro ⟨i,l⟩ h
    by_cases hi : i = r
    · exact Or.inr (Or.inl ⟨l,Set.mem_univ l,by rw [hi]⟩)
    by_cases hi' : i = t
    · exact Or.inr (Or.inr ⟨l,Set.mem_univ l,by rw [hi']⟩)
    exact Or.inl ⟨h,hi,hi'⟩
  have h := (Set.ncard_le_ncard hs).trans (Set.ncard_union_le _ _)
  have hu := (Set.ncard_union_le (row r) (row t)).trans (Nat.add_le_add (hr r) (hr t))
  have hv := F.card j k hk
  omega

def update (Flag : ι → Option ι → Prop) (L : ι → Option ι → Set (ι × ι)) (R : Routes ι)
    (h : Small D) : Forest ι :=
  fun j k r t ↦ if Flag j k then
    bindLaw (pick (j,j) (usable (L j k) r t)) (fun z ↦
      bindLaw (pick j (R.more j z.1 z.2)) (fun m ↦
        bindLaw (pick j (R.last j z.1 z.2 m)) (fun p ↦
          joined h j r t z.1 z.2 m p (R.aux j z.1 z.2 m))))
  else pointLaw ∅

/-- Expectations over the choices without the internal rejection draw. -/
def sample (L : ι → Option ι → Set (ι × ι)) (R : Routes ι)
    (j : ι) (k : Option ι) (r t : ι) (f : ι → ι → ι → ι → ℝ) :=
  (pick (j,j) (usable (L j k) r t)).avg (fun z ↦
    (pick j (R.more j z.1 z.2)).avg (fun m ↦
      (pick j (R.last j z.1 z.2 m)).avg (fun p ↦ f z.1 z.2 m p)))

lemma sample_bound (F : Fan n Flag L R) (hι : Fintype.card ι = n) (hn : 0 < n)
    {j : ι} {k : Option ι} (hk : Flag j k) (r t : ι) (f : ι → ι → ι → ι → ℝ)
    (g : ι × ι → ℝ) (hg : ∀ z, 0 ≤ g z)
    (h : ∀ i l, (i,l) ∈ L j k → i ≠ r → i ≠ t →
      (pick j (R.more j i l)).avg (fun m ↦ (pick j (R.last j i l m)).avg (fun p ↦
        f i l m p)) ≤ g (i,l)) :
    1000000*(n:ℝ) * sample L R j k r t f ≤ ∑ z, if z ∈ L j k then g z else 0 := by
  let S := usable (L j k) r t
  have hS := usable_many F hι hk r t
  have hs : 0 < S.ncard := by unfold S; omega
  have hf : sample L R j k r t f ≤ (pick (j,j) S).avg g :=
    pick_mono (j,j) S hs fun z hz ↦ h _ _ hz.1 hz.2.1 hz.2.2
  have hS' : 1000000*(n:ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS
  apply (mul_le_mul_of_nonneg_left hf (by positivity : (0:ℝ) ≤ 1000000*n)).trans
  apply (mul_le_mul_of_nonneg_right hS' (avg_nonneg _ hg)).trans
  rw [pick_scaled _ _ hs]
  apply sum_le_sum
  intro z _
  by_cases hz : z ∈ S
  · simp [hz,show z ∈ L j k from hz.1]
  · simp only [if_neg hz]
    split
    · exact hg z
    · exact le_rfl

end Rota.Girth.Four
