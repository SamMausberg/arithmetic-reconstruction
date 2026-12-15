import Arithmetic.Bases.Prefix.DeltaFlag

/-! Consequences for repeated rows and parallel copies thereof. -/
noncomputable section
open Set Function
namespace Rota.Delta

variable {α ι : Type*} [Finite ι] {n : ℕ} {s t : ι}
  {M : Matroid α} {B : ι → Set α} {Z : Set α}

/-- Initial segments of a basis ordering. -/
def segment (f : Fin n → α) (k : ℕ) := {x | ∃ i, i.val < k ∧ f i = x}

lemma segment_mono (f : Fin n → α) : Monotone (segment f) := by
  rintro i j h x ⟨a,ha,rfl⟩
  exact ⟨a,ha.trans_le h,rfl⟩

lemma segment_subset (f : Fin n → α) (k : ℕ) : segment f k ⊆ range f := by
  rintro x ⟨a,_,rfl⟩
  exact mem_range_self _

lemma segment_card {f : Fin n → α} (hf : Injective f) {k : ℕ} (hk : k ≤ n) :
    (segment f k).ncard = k := by
  have he : segment f k = range (f ∘ Fin.castLE hk) := by
    ext x
    constructor
    · rintro ⟨a,ha,rfl⟩
      exact ⟨⟨a.val,ha⟩,rfl⟩
    · rintro ⟨a,rfl⟩
      exact ⟨_,a.isLt,rfl⟩
  rw [he,ncard_range_of_injective (hf.comp (Fin.castLE_injective hk)),Nat.card_fin]

lemma basis_order (hr : M.eRank = ↑n) (hZ : M.IsBase Z) :
    ∃ f : Fin n → α, Injective f ∧ range f = Z := by
  have hfin : Z.Finite := by
    rw [← encard_lt_top_iff,hZ.encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  letI : Finite Z := finite_coe_iff.mpr hfin
  have hc : Z.ncard = n := ENat.coe_inj.mp
    (hfin.cast_ncard_eq.trans (hZ.encard_eq_eRank.trans hr))
  obtain ⟨e⟩ : Nonempty (Fin n ≃ Z) :=
    Finite.card_eq.mp (by rw [Nat.card_fin,Nat.card_coe_set_eq,hc])
  exact ⟨Subtype.val ∘ e,Subtype.val_injective.comp e.injective,by
    rw [range_comp,e.range_eq_univ,image_univ,Subtype.range_val]⟩

/-- The ordinary rows may use arbitrary labels in the same parallel classes
    as the reference basis. -/
theorem parallel_copies (hr : M.eRank = ↑(Nat.card ι)) (hst : s ≠ t)
    (hb : ∀ i, M.IsBase (B i)) (hZ : M.IsBase Z)
    (ho : ∀ i, i ≠ s → i ≠ t → ∃ g : Z → α, Injective g ∧
      ∀ x, g x ∈ B i ∩ M.closure {x.val}) :
    ∃ A : ι → ι → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ j, M.IsBase (range fun i ↦ A i j) := by
  let n := Nat.card ι
  have hn : 2 ≤ n := by
    have hh := ncard_le_ncard (show ({s,t} : Set ι) ⊆ univ from subset_univ _)
    rwa [ncard_pair hst,ncard_univ] at hh
  let h := n / 2 - 1
  let δ := n % 2
  have hd : δ ≤ 1 := by unfold δ; omega
  have he : Nat.card ι = 2*(h+1)+δ := by change n = _; unfold h δ; omega
  obtain ⟨f,hf,hZ'⟩ := basis_order hr hZ
  let F (j : ℕ) := M.closure (segment f (2*j))
  have hrk (j : ℕ) (hj : j ≤ h+1) : M.eRk (F j) = ↑(2*j : ℕ) := by
    have hs := (segment_subset f (2*j)).trans hZ'.subset
    have hi := hZ.indep.subset hs
    have hfin := (finite_range f).subset (segment_subset f (2*j))
    rw [show F j = M.closure _ from rfl,M.eRk_closure_eq,hi.eRk_eq_encard,
      ← hfin.cast_ncard_eq,segment_card hf (by omega)]
  apply rank_two_flag hd he hr hst hb (fun _ _ h ↦
    M.closure_mono (segment_mono f (Nat.mul_le_mul_left 2 h))) hrk
  intro i hi hi' j hj
  obtain ⟨g,hg,hg'⟩ := ho i hi hi'
  have hfin : (B i).Finite := by
    rw [← encard_lt_top_iff,(hb i).encard_eq_eRank,hr]
    exact ENat.coe_lt_top _
  have hfin' := hfin.inter_of_left (F j)
  apply le_antisymm
  · apply ENat.coe_le_coe.mp
    rw [hfin'.cast_ncard_eq,← ((hb i).indep.subset inter_subset_left).eRk_eq_encard,← hrk j hj]
    exact M.eRk_mono inter_subset_right
  let f' (k : Fin n) : Z := ⟨f k,hZ'.subset (mem_range_self _)⟩
  have hf' : Injective f' := fun _ _ h ↦ hf (congrArg Subtype.val h)
  have hs : segment (g ∘ f') (2*j) ⊆ B i ∩ F j := by
    rintro x ⟨a,ha,rfl⟩
    have hh := hg' (f' a)
    exact ⟨hh.1,M.closure_mono (singleton_subset_iff.mpr (show f a ∈ segment f (2*j) from ⟨a,ha,rfl⟩)) hh.2⟩
  have hh := ncard_le_ncard hs hfin'
  rw [segment_card (hg.comp hf') (show 2*j ≤ n by change n = _ at he; omega)] at hh
  exact hh

/-- Rota for any two exceptional bases and a single repeated basis. -/
theorem repeated (hr : M.eRank = ↑(Nat.card ι)) (hst : s ≠ t)
    (hb : ∀ i, M.IsBase (B i)) (hZ : M.IsBase Z)
    (ho : ∀ i, i ≠ s → i ≠ t → B i = Z) :
    ∃ A : ι → ι → α, (∀ i, BijOn (A i) univ (B i)) ∧
      ∀ j, M.IsBase (range fun i ↦ A i j) := by
  apply parallel_copies hr hst hb hZ
  intro i hi hi'
  rw [ho i hi hi']
  refine ⟨Subtype.val,Subtype.val_injective,fun x ↦ ⟨x.property,?_⟩⟩
  exact M.mem_closure_of_mem (mem_singleton _) (singleton_subset_iff.mpr (hZ.subset_ground x.property))

end Rota.Delta
