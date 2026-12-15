import Arithmetic.Bases.Packing.RotaEnergyChoose
import Arithmetic.Bases.Packing.RotaEnergyDrop

/-!
# Translating palette choices to simultaneous basis exchanges
-/
noncomputable section
open scoped Classical
namespace Rota.Energy
open Matroid Finset

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {M : Matroid α} {b c : α → ι} {T C D X Y : Set α} {r : ℕ}
  {j l : ι} {A E : Finset ι}

def colors (T : Set α) (c : α → ι) (D : Set α) : Finset ι :=
  (c '' (T ∩ D)).toFinset

def palettes (T : Set α) (c b : α → ι) (j : ι) := colors T c (fiber b j)

def Free (T : Set α) (c b : α → ι) : Prop :=
  ∀ j, Set.InjOn c (T ∩ fiber b j)

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
lemma free_iff : Free T c b ↔ ∀ x ∈ T, ∀ y ∈ T, b x = b y → c x = c y → x = y :=
  ⟨fun h x hx y hy he ↦ h (b y) (show x ∈ T ∩ fiber b (b y) from ⟨hx,he⟩) ⟨hy,rfl⟩,
   fun h _ x hx y hy ↦ h x hx.1 y hy.1 (Eq.trans hx.2 (Eq.symm hy.2))⟩

omit [Fintype ι] in
lemma mem_colors {a : ι} : a ∈ colors T c D ↔ ∃ x ∈ T ∩ D, c x = a :=
  Set.mem_toFinset

omit [Fintype ι] in
lemma colors_card : #(colors T c D) ≤ (T ∩ D).ncard := by
  rw [colors,← Set.ncard_eq_toFinset_card']
  exact Set.ncard_image_le

omit [Fintype ι] in
lemma colors_size (h : Set.InjOn c (T ∩ D)) :
    #(colors T c D) = (T ∩ D).ncard := by
  rw [colors,← Set.ncard_eq_toFinset_card',Set.ncard_image_of_injOn h]

omit [Fintype ι] [DecidableEq ι] in
lemma in_base (hD : M.IsBase D) (hr : M.eRk T ≤ r) : (T ∩ D).ncard ≤ r := by
  have hi := hD.indep.subset (show T ∩ D ⊆ D from Set.inter_subset_right)
  have he := (hi.encard_le_eRk_of_subset Set.inter_subset_left).trans hr
  rw [← (Set.toFinite _).cast_ncard_eq] at he
  exact_mod_cast he

lemma bounded (hc : ∀ i, M.IsBase (fiber c i)) (hb : ∀ i, M.IsBase (fiber b i))
    (hr : M.eRk T ≤ r) : Bounded (palettes T c b) r := by
  constructor
  · intro x
    have eq : cols (palettes T c b) x = colors T b (fiber c x) := by
      ext j
      simp only [cols,palettes,mem_filter,mem_univ,true_and,mem_colors,Set.mem_inter_iff,fiber,
        Set.mem_setOf_eq]
      exact ⟨fun ⟨y,⟨ht,hy⟩,he⟩ ↦ ⟨y,⟨ht,he⟩,hy⟩,
        fun ⟨y,⟨ht,he⟩,hy⟩ ↦ ⟨y,⟨ht,hy⟩,he⟩⟩
    rw [eq]
    exact colors_card.trans (in_base (hc x) hr)
  exact fun j ↦ colors_card.trans (in_base (hb j) hr)

omit [Fintype ι] in
lemma move_colors (h : Set.InjOn c (T ∩ C)) (h' : Set.InjOn c (T ∩ D))
    (hx : X ⊆ C) (hy : Y ⊆ D) (hd : ∀ i ∈ colors T c Y, i ∉ colors T c C) :
    Set.InjOn c (T ∩ ((C \ X) ∪ Y)) ∧
    colors T c ((C \ X) ∪ Y) = (colors T c C \ colors T c X) ∪ colors T c Y := by
  have sep {x y : α} (ht : x ∈ T) (hu : y ∈ T) (hc : x ∈ C) (hj : y ∈ Y) :
      c x ≠ c y := fun he ↦ hd (c y) (mem_colors.mpr ⟨y,⟨hu,hj⟩,rfl⟩)
        (mem_colors.mpr ⟨x,⟨ht,hc⟩,he⟩)
  constructor
  · rintro x ⟨ht,hc|hj⟩ y ⟨hu,hc'|hj'⟩ he
    · exact h ⟨ht,hc.1⟩ ⟨hu,hc'.1⟩ he
    · exact (sep ht hu hc.1 hj' he).elim
    · exact (sep hu ht hc'.1 hj he.symm).elim
    exact h' ⟨ht,hy hj⟩ ⟨hu,hy hj'⟩ he
  ext i
  rw [mem_union,mem_sdiff,mem_colors,mem_colors,mem_colors,mem_colors]
  constructor
  · rintro ⟨x,⟨ht,hc|hj⟩,rfl⟩
    · refine Or.inl ⟨⟨x,⟨ht,hc.1⟩,rfl⟩,?_⟩
      rintro ⟨y,⟨hu,hy⟩,he⟩
      exact hc.2 ((h ⟨hu,hx hy⟩ ⟨ht,hc.1⟩ he) ▸ hy)
    exact Or.inr ⟨x,⟨ht,hj⟩,rfl⟩
  rintro (⟨⟨x,⟨ht,hc⟩,rfl⟩,hn⟩|⟨x,⟨ht,hj⟩,rfl⟩)
  · exact ⟨x,⟨ht,Or.inl ⟨hc,fun hm ↦ hn ⟨x,⟨ht,hm⟩,rfl⟩⟩⟩,rfl⟩
  exact ⟨x,⟨ht,Or.inr hj⟩,rfl⟩

def swap (b : α → ι) (j l : ι) (X Y : Set α) (x : α) :=
  if x ∈ X then l else if x ∈ Y then j else b x

omit [Fintype α] [Fintype ι] [DecidableEq ι] in
lemma swap_eq (hjl : j ≠ l) (hx : X ⊆ fiber b j) (hy : Y ⊆ fiber b l) :
    fiber (swap b j l X Y) j = (fiber b j \ X) ∪ Y ∧
    fiber (swap b j l X Y) l = (fiber b l \ Y) ∪ X ∧
    ∀ i, i ≠ j → i ≠ l → fiber (swap b j l X Y) i = fiber b i := by
  have h1 (x : α) (h : x ∈ X) : b x = j := hx h
  have h2 (x : α) (h : x ∈ Y) : b x = l := hy h
  refine ⟨?_,?_,?_⟩
  all_goals
    try intro i hij hil
    ext x
    simp only [fiber,swap,Set.mem_setOf_eq,Set.mem_diff,Set.mem_union]
    specialize h1 x
    specialize h2 x
    split_ifs <;> grind

lemma shuffle {I J : Finset ι} (hb : ∀ i, M.IsBase (fiber b i)) (hf : Free T c b)
    (hs : Split (palettes T c b) r I J) :
    ∃ a : α → ι, (∀ i, M.IsBase (fiber a i)) ∧ Free T c a ∧
      value (palettes T c a) < value (palettes T c b) := by
  obtain ⟨j,l,A,E,h⟩ := hs.choose
  let W : Set α := {x | x ∈ T ∩ fiber b j ∧ c x ∈ A}
  let Z : Set α := {x | x ∈ fiber b l ∧ (x ∈ T → c x ∉ E)}
  have hw : W ⊆ fiber b j := fun _ hx ↦ hx.1.2
  have hz : Z ⊆ fiber b l := fun _ hx ↦ hx.1
  have he : (fiber b l \ Z).ncard ≤ #E := by
    have ho {x : α} (hx : x ∈ fiber b l \ Z) : x ∈ T ∩ fiber b l ∧ c x ∈ E := by
      have hu : ¬ (x ∈ T → c x ∉ E) := fun hp ↦ hx.2 ⟨hx.1,hp⟩
      simp only [Classical.not_imp,not_not] at hu
      exact ⟨⟨hu.1,hx.1⟩,hu.2⟩
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn c (fun _ hx ↦ (ho hx).2)
      (fun _ hx _ hy e ↦ hf l (ho hx).1 (ho hy).1 e)
  have ha : #A ≤ W.ncard := by
    rw [← Set.ncard_coe_finset]
    apply le_trans _ (Set.ncard_image_le (s := W) (f := c))
    refine Set.ncard_le_ncard ?_
    intro i hi
    obtain ⟨x,hx,hc⟩ := mem_colors.mp (mem_sdiff.mp (h.inA hi)).1
    exact ⟨x,⟨hx,hc.symm ▸ hi⟩,hc⟩
  have hd : Disjoint (fiber b j) (fiber b l) := Set.disjoint_left.mpr (fun x hx hy ↦
    h.ne ((show b x = j from hx).symm.trans hy))
  obtain ⟨X,hx,Y,hy,hne,heq,hj,hl⟩ := SparseRows.movable_exchange (hb j) (hb l)
    hd hw hz (he.trans_lt (h.size.trans_le ha))
  have hX := hx.trans hw
  have hY := hy.trans hz
  have ht : X ⊆ T := fun _ hm ↦ (hx hm).1.1
  have hleft : colors T c X ⊆ A := by
    intro i hi
    obtain ⟨x,hx',rfl⟩ := mem_colors.mp hi
    exact (hx hx'.2).2
  have hright : colors T c Y ⊆ palettes T c b l \ E := by
    intro i hi
    obtain ⟨x,hy',rfl⟩ := mem_colors.mp hi
    exact mem_sdiff.mpr ⟨mem_colors.mpr ⟨x,⟨hy'.1,hY hy'.2⟩,rfl⟩,(hy hy'.2).2 hy'.1⟩
  have hXc : #(colors T c X) = X.ncard := by
    rw [colors_size ((hf j).mono
      (show T ∩ X ⊆ T ∩ fiber b j from fun _ ha ↦ ⟨ha.1,hX ha.2⟩)),Set.inter_eq_self_of_subset_right ht]
  have hYc : #(colors T c Y) ≤ #(colors T c X) :=
    colors_card.trans ((Set.ncard_le_ncard Set.inter_subset_right).trans_eq (heq.symm.trans hXc.symm))
  have hn : (colors T c X).Nonempty := card_pos.mp (hXc.symm ▸ (Set.ncard_pos (Set.toFinite X)).mpr hne)
  obtain ⟨ej,el,ek⟩ := swap_eq h.ne hX hY
  obtain ⟨hjf,hjp⟩ := move_colors (hf j) (hf l) hX hY
    (fun _ hi ↦ (mem_sdiff.mp (h.inB (hright hi))).2)
  obtain ⟨hlf,hlp⟩ := move_colors (hf l) (hf j) hY hX
    (fun _ hi ↦ (mem_sdiff.mp (h.inA (hleft hi))).2)
  refine ⟨swap b j l X Y,?_,?_,h.drop hs.toBounded hs.large ?_ hleft hright hn hYc⟩
  · intro i
    by_cases he : i = j
    · rw [he,ej]; exact hj
    by_cases hl' : i = l
    · rw [hl',el]; exact hl
    rw [ek i he hl']
    exact hb i
  · intro i
    by_cases he : i = j
    · rw [he,ej]; exact hjf
    by_cases hl' : i = l
    · rw [hl',el]; exact hlf
    rw [ek i he hl']
    exact hf i
  refine ⟨?_,?_,?_,hleft.trans h.inA,hright.trans h.inB⟩
  · unfold palettes
    rw [ej,hjp]
  · unfold palettes
    rw [el,hlp]
  exact fun i hij hil ↦ congrArg (colors T c) (ek i hij hil)

def SpreadOut (T : Set α) (c b : α → ι) (r : ℕ) : Prop :=
  ∀ I J, ¬ Split (palettes T c b) r I J

lemma spreadOut_exists (ho : PartialPacking M c T) (r : ℕ) :
    ∃ b, (∀ i, M.IsBase (fiber b i)) ∧ Free T c b ∧ SpreadOut T c b r := by
  let G := univ.filter (fun b : α → ι ↦ (∀ i, M.IsBase (fiber b i)) ∧ Free T c b)
  obtain ⟨b₀,hb₀,hf₀⟩ := ho
  have hn : G.Nonempty := ⟨b₀,mem_filter.mpr ⟨mem_univ _,hb₀,free_iff.mpr hf₀⟩⟩
  obtain ⟨b,hbg,hmin⟩ := G.exists_min_image (fun a ↦ value (palettes T c a)) hn
  obtain ⟨hb,hf⟩ := (mem_filter.mp hbg).2
  refine ⟨b,hb,hf,?_⟩
  intro I J hs
  obtain ⟨a,ha,haf,hl⟩ := shuffle hb hf hs
  exact hl.not_ge (hmin a (mem_filter.mpr ⟨mem_univ _,ha,haf⟩))

end Rota.Energy
