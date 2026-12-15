import Arithmetic.Bases.Packing.RotaCorePressure
import Arithmetic.Bases.Packing.RotaCoreBalance

/-! Paying for designated arrivals in a column.
When the wall is still short, the incoming point must have a copy
among the newly marked labels. After the first long wall, every
further step there consumes one of the remaining positions. -/
noncomputable section
open scoped Classical
namespace Rota.Concentrated
open Matroid Girth Set Regular Path Partial

variable {α ι : Type*} [Fintype α] [Fintype ι]
    {M : Matroid α} {c b : α → ι} {n d : ℕ} {F T W X Y : Set α}
    {x f : α} {j : ι} {R S : Finset α} {U : ι ⊕ α → Finset (ι ⊕ α)}

def Copies (M : Matroid α) (F T : Set α) (n d : ℕ) : Prop :=
  ∀ x ∈ T, ∀ X Y : Set α, M.Indep Y → x ∉ M.closure X → x ∈ M.closure Y →
    Y.ncard < n - d → ∃ y ∈ Y \ X, y ∈ T ∪ F

def jump (M : Matroid α) (F : Set α) (b : α → ι) (f x y : α) :=
  circuitStep M (name b) f x y ∧ y ∉ F

def coins (n d : ℕ) (T Y : Set α) :=
  (Y ∩ T).ncard + (Y.ncard + d + 1 - n)

def Funded (n d : ℕ) (T F : Set α) (b : α → ι) (f : α)
    (R : Finset α) (U : ι ⊕ α → Finset (ι ⊕ α)) : Prop :=
  ∀ j, (paid (U (.inl j))).card ≤ coins n d T (wall F R b f j)

omit [Fintype ι] in
lemma coins_mono (n d : ℕ) (T : Set α) (h : X ⊆ Y) : coins n d T X ≤ coins n d T Y :=
  Nat.add_le_add (ncard_le_ncard (inter_subset_inter_left T h))
    (Nat.sub_le_sub_right (Nat.add_le_add_right (Nat.add_le_add_right (ncard_le_ncard h) _) _) _)

omit [Fintype ι] in
lemma coins_pay (h : Copies M F T n d) (hx : x ∈ T) (hy : M.Indep Y)
    (hxy : X ⊂ Y) (hfy : Y ∩ F ⊆ X) (ha : x ∉ M.closure X) (hb : x ∈ M.closure Y) :
    coins n d T X + 1 ≤ coins n d T Y := by
  have hc := Set.ncard_lt_ncard hxy
  have ht := Set.inter_subset_inter_left T hxy.1
  unfold coins
  by_cases he : Y.ncard < n - d
  · obtain ⟨y,⟨hy,hx⟩,htf⟩ := h x hx X Y hy ha hb he
    have hs : X ∩ T ⊂ Y ∩ T :=
      ⟨ht,fun hh ↦ hx (hh ⟨hy,htf.resolve_right (fun he ↦ hx (hfy ⟨hy,he⟩))⟩).1⟩
    have := Set.ncard_lt_ncard hs
    omega
  · have := Set.ncard_le_ncard ht
    omega

omit [Fintype α] [Fintype ι] in
lemma wall_mono (h : R ⊆ S) (F : Set α) (b : α → ι) (f : α) (j : ι) :
    wall F R b f j ⊆ wall F S b f j := by
  rintro _ (hx|hx)
  · exact .inl hx
  · exact .inr ⟨⟨h hx.1.1,hx.1.2⟩,hx.2⟩

omit [Fintype α] [Fintype ι] in
lemma arrival (hb : ∀ j, M.IsBase (fiber b j))
    (hchild : ∃ y ∉ R, y ≠ f ∧ name b y = .inl j ∧ jump M F b f x y)
    (hmarked : ∀ y, y ≠ f → name b y = .inl j → jump M F b f x y → y ∈ S) :
    x ∈ M.closure (wall F S b f j) := by
  obtain ⟨y,_,_,hy,hs,_⟩ := hchild
  rw [step_name] at hs
  unfold circuitStep at hs
  rw [name_eq.mp hy] at hs
  have hc := (shortCol_indep hb f j).fundCircuit_isCircuit hs.1 hs.2.1
  have hx := hc.mem_closure_diff_singleton_of_mem (M.mem_fundCircuit x _)
  apply M.closure_mono _ hx
  rintro z ⟨hz,hzx⟩
  have hz' : z ∈ shortCol b f j := (M.fundCircuit_subset_insert _ _ hz).resolve_left hzx
  by_cases hf : z ∈ F
  · exact .inl ⟨hf,hz'.2⟩
  have he : circuitStep M b f x z := by
    unfold circuitStep
    rw [hz'.2]
    exact ⟨hs.1,hs.2.1,hz⟩
  exact .inr ⟨⟨hmarked z hz'.1 (name_eq.mpr hz'.2) ⟨step_name.mpr he,hf⟩,hz'.1⟩,hz'.2⟩

omit [Fintype α] [Fintype ι] in
lemma empty_funds (n d : ℕ) (T F : Set α) (b : α → ι) (f : α) :
    Funded n d T F b f {f} (fun _ ↦ ∅) := by
  intro j
  simp [paid]

variable [DecidableEq α] [DecidableEq ι]

omit [Fintype ι] in
lemma Funded.advance (h : Funded n d T F b f R U)
    (hc : Copies M F T n d) (hb : ∀ j, M.IsBase (fiber b j)) (hw : W ⊆ T)
    (hRS : R ⊆ S) (hx : x ∉ M.closure (wall F R b f j))
    (hchild : ∃ y ∉ R, y ≠ f ∧ name b y = .inl j ∧ jump M F b f x y)
    (hmarked : ∀ y, y ≠ f → name b y = .inl j → jump M F b f x y → y ∈ S) :
    Funded n d T F b f S (extend U (.inl j) (tag W c x)) := by
  intro k
  have hu := (h k).trans (coins_mono n d T (wall_mono hRS F b f k))
  by_cases he : k = j
  · subst k
    rw [extend, if_pos rfl]
    by_cases ht : x ∈ W
    · have hh := arrival hb hchild hmarked
      have hs : wall F R b f j ⊂ wall F S b f j :=
        ⟨wall_mono hRS F b f j, fun hz ↦ hx (M.closure_mono hz hh)⟩
      have hv := coins_pay hc (hw ht) ((hb j).indep.subset (wall_sub F S b f j)) hs
        (fun y hy ↦ .inl ⟨hy.2,wall_sub F S b f j hy.1⟩) hx hh
      refine le_trans ?_ ((Nat.add_le_add_right (h j) 1).trans hv)
      simp only [paid,Finset.filter_insert]
      split
      · exact Finset.card_insert_le _ _
      · omega
    · simpa [paid,Finset.filter_insert,tag,ht] using hu
  · rw [extend,if_neg (show (Sum.inl k : ι ⊕ α) ≠ .inl j by simpa using he)]
    exact hu

end Rota.Concentrated
