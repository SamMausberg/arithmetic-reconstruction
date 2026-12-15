import Arithmetic.Bases.Packing.MatroidPathDef

/-! A partial path is already encoded by a permutation, sending its current
endpoint to the vacant root. Only the other moved labels have been committed. -/

namespace Rota.Path
open Finset
variable {α ι : Type*} [DecidableEq α] [DecidableEq ι]

def Absent (c b : α → ι) (f : α) (i j : ι) : Prop :=
  ∀ y, y ≠ f → b y = j → c y ≠ i

def Active (f : α) (σ : Equiv.Perm α) (x : α) : Prop :=
  σ x ≠ x ∧ σ x ≠ f

/-- A marked endpoint stores a partial path. Besides the triangular condition
we remember that all children of every committed step are marked. -/
structure Walk (c b : α → ι) (f : α) (Step : α → α → Prop)
    (R : Finset α) (d : α → ℕ) (x : α) (σ : Equiv.Perm α) (e : ι → Finset ι) : Prop where
  last : σ x = f
  src : ∀ z, σ z ≠ z → z ∈ R
  vacant : ∀ z, Active f σ z → Absent c b f (c z) (b (σ z))
  unique : ∀ z w, Active f σ z → Active f σ w → b (σ z) = b (σ w) → c z = c w → z = w
  step : ∀ z, Active f σ z → Step z (σ z)
  children : ∀ z, Active f σ z → ∀ v, v ≠ f → b v = b (σ z) → Step z v → v ∈ R
  triangular : ∀ z w, Active f σ z → Active f σ w →
    b (σ z) = b (σ w) → Step z (σ w) → d (σ w) < d (σ z) ∨ w = z
  used : ∀ z, Active f σ z → b (σ z) ∈ e (c z)

variable {c b : α → ι} {f : α} {Step : α → α → Prop} {R S : Finset α} {d d' : α → ℕ}
  {x y : α} {σ : Equiv.Perm α} {e : ι → Finset ι} {j : ι}

omit [DecidableEq α] [DecidableEq ι] in
lemma Walk.dest (p : Walk c b f Step R d x σ e) {z : α} (hz : Active f σ z) : σ z ∈ R :=
  p.children z hz _ hz.2 rfl (p.step z hz)

omit [DecidableEq α] [DecidableEq ι] in
lemma Walk.lift (p : Walk c b f Step R d x σ e) (hRS : R ⊆ S)
    (hd : ∀ z ∈ R, d' z = d z) : Walk c b f Step S d' x σ e where
  last := p.last
  src z hz := hRS (p.src z hz)
  vacant := p.vacant
  unique := p.unique
  step := p.step
  children z hz v hv h₁ h₂ := hRS (p.children z hz v hv h₁ h₂)
  triangular z w hz hw h₁ h₂ := by
    rw [hd _ (p.dest hz), hd _ (p.dest hw)]
    exact p.triangular z w hz hw h₁ h₂
  used := p.used

/-- The row of a new edge gets one additional used destination. -/
def extend (e : ι → Finset ι) (i j k : ι) : Finset ι :=
  if k = i then insert j (e k) else e k

lemma subset_extend (e : ι → Finset ι) (i j k : ι) : e k ⊆ extend e i j k := by
  unfold extend
  split
  · exact subset_insert _ _
  · exact Subset.rfl

lemma Walk.append (p : Walk c b f Step R d x σ e)
    (hx : x ∈ R) (hy : y ∈ S) (hne : y ∉ R) (hyf : y ≠ f) (hb : b y = j)
    (hstep : Step x y) (hchildren : ∀ v, v ≠ f → b v = j → Step x v → v ∈ S)
    (hfree : Absent c b f (c x) j) (hnew : j ∉ e (c x))
    (hRS : R ⊆ S) (hd : ∀ z ∈ R, d' z = d z) (hlt : ∀ z ∈ R, d' z < d' y) :
    ∃ τ, Walk c b f Step S d' y τ (extend e (c x) j) := by
  let τ := (Equiv.swap x y).trans σ
  have hfix : σ y = y := by
    by_contra hp
    exact hne (p.src y hp)
  have tx : τ x = y := by simp [τ, hfix]
  have ty : τ y = f := by simp [τ, p.last]
  have te : ∀ z, z ≠ x → z ≠ y → τ z = σ z := by
    intro z h₁ h₂
    simp [τ, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
  have hcases : ∀ z, Active f τ z → z = x ∨ (Active f σ z ∧ τ z = σ z) := by
    intro z hz
    by_cases hz' : z = x
    · exact Or.inl hz'
    have hzy : z ≠ y := by rintro rfl; exact hz.2 ty
    have h := te z hz' hzy
    right
    exact ⟨⟨h ▸ hz.1, h ▸ hz.2⟩, h⟩
  have hu : ∀ z, Active f σ z → b (σ z) = j → c z = c x → False := by
    intro z hz hz' heq
    apply hnew
    rw [← heq, ← hz']
    exact p.used z hz
  refine ⟨τ, ty, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hz' : z = x
    · exact hz' ▸ hRS hx
    by_cases hzy : z = y
    · exact hzy ▸ hy
    rw [te z hz' hzy] at hz
    exact hRS (p.src z hz)
  · intro z hz
    rcases hcases z hz with rfl | ⟨ha, ht⟩
    · rwa [tx, hb]
    · rw [ht]
      exact p.vacant z ha
  · intro z w hz hw heq heq'
    rcases hcases z hz with rfl | ⟨ha, ht⟩ <;>
      rcases hcases w hw with rfl | ⟨ha', ht'⟩
    · rfl
    · rw [tx, hb, ht'] at heq
      exact (hu w ha' heq.symm heq'.symm).elim
    · rw [ht, tx, hb] at heq
      exact (hu z ha heq heq').elim
    · rw [ht, ht'] at heq
      exact p.unique z w ha ha' heq heq'
  · intro z hz
    rcases hcases z hz with rfl | ⟨ha, ht⟩
    · rwa [tx]
    · rw [ht]
      exact p.step z ha
  · intro z hz v hv heq hs
    rcases hcases z hz with rfl | ⟨ha, ht⟩
    · rw [tx, hb] at heq
      exact hchildren v hv heq hs
    · rw [ht] at heq
      exact hRS (p.children z ha v hv heq hs)
  · intro z w hz hw heq hs
    rcases hcases z hz with rfl | ⟨ha, ht⟩ <;>
      rcases hcases w hw with rfl | ⟨ha', ht'⟩
    · exact Or.inr rfl
    · rw [tx, ht']
      exact Or.inl (hlt _ (p.dest ha'))
    · rw [ht, tx] at heq
      rw [tx] at hs
      exact (hne (p.children z ha y hyf heq.symm hs)).elim
    · rw [ht, ht'] at heq
      rw [ht'] at hs
      rw [ht, ht', hd _ (p.dest ha), hd _ (p.dest ha')]
      exact p.triangular z w ha ha' heq hs
  · intro z hz
    rcases hcases z hz with rfl | ⟨ha, ht⟩
    · simp [tx, hb, extend]
    · rw [ht]
      exact subset_extend _ _ _ _ (p.used z ha)


variable [Fintype α]

/-- The old score does not need the root. The new score counts every moved
label on top of the stationary labels' contribution. -/
lemma score_gain (hdup : ∃ y, y ≠ f ∧ b y = b f ∧ c y = c f)
    (hroot : σ f ≠ f)
    (habs : ∀ z, σ z ≠ z → Absent c b f (c z) (b (σ z)))
    (hdist : ∀ z w, σ z ≠ z → σ w ≠ w → b (σ z) = b (σ w) → c z = c w → z = w) :
    score c b < score c (b ∘ σ) := by
  let M := univ.filter fun z ↦ σ z ≠ z
  let K := univ.filter fun z ↦ σ z = z
  let old := fun z ↦ (c z, b z)
  let fresh := fun z ↦ (c z, b (σ z))
  have hf : f ∈ M := by simp [M, hroot]
  have hsub : univ.image old ⊆ K.image old ∪ (M.erase f).image old := by
    have h : ∀ z, z ≠ f → old z ∈ K.image old ∪ (M.erase f).image old := by
      intro z hz
      by_cases hfix : σ z = z
      · exact mem_union_left _ (mem_image_of_mem old (by simp [K, hfix]))
      · exact mem_union_right _ (mem_image_of_mem old (by simp [M, hz, hfix]))
    intro p hp
    obtain ⟨z, _, rfl⟩ := mem_image.mp hp
    by_cases hz : z = f
    · subst z
      obtain ⟨y, hy, hb, hc⟩ := hdup
      have hEq : old f = old y := by simp [old, hb, hc]
      rw [hEq]
      exact h y hy
    · exact h z hz
  have hsub' : K.image old ∪ M.image fresh ⊆ univ.image fresh := by
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨z, hz, rfl⟩ := mem_image.mp hp
      exact mem_image.mpr ⟨z, mem_univ _, by simp [old, fresh, (mem_filter.mp hz).2]⟩
    · obtain ⟨z, _, rfl⟩ := mem_image.mp hp
      exact mem_image_of_mem _ (mem_univ _)
  have hdj : Disjoint (K.image old) (M.image fresh) := by
    refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    obtain ⟨z, hz, heq⟩ := mem_image.mp hp'
    have hy' : y ≠ f := by
      rintro rfl
      exact hroot (mem_filter.mp hy).2
    exact habs z (mem_filter.mp hz).2 y hy' (congrArg Prod.snd heq.symm)
      (congrArg Prod.fst heq.symm)
  have hinj : Set.InjOn fresh (M : Set α) := by
    intro z hz w hw heq
    exact hdist z w (mem_filter.mp hz).2 (mem_filter.mp hw).2
      (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  change (univ.image old).card < (univ.image fresh).card
  have bound := (card_le_card hsub).trans (card_union_le _ _)
  have bound' := card_le_card hsub'
  rw [card_union_of_disjoint hdj, card_image_of_injOn hinj] at bound'
  have hi : ((M.erase f).image old).card ≤ (M.erase f).card := card_image_le
  have hcard := card_erase_add_one hf
  omega

lemma Walk.finish {End : α → Prop} (p : Walk c b f Step R d x σ e)
    (hdup : ∃ y, y ≠ f ∧ b y = b f ∧ c y = c f)
    (hfree : Absent c b f (c x) (b f)) (hnew : b f ∉ e (c x))
    (hend : End x) : Improvement c b f Step End σ d := by
  have toEnd : ∀ z, σ z = f → z = x := fun z hz ↦ σ.injective (hz.trans p.last.symm)
  have hroot : σ f ≠ f := by
    intro h
    obtain ⟨y, hy, hb, hc⟩ := hdup
    exact hfree y hy hb (hc.trans (congrArg c (toEnd f h)))
  have habs : ∀ z, σ z ≠ z → Absent c b f (c z) (b (σ z)) := by
    intro z hz
    by_cases hs : σ z = f
    · rw [hs, toEnd z hs]
      exact hfree
    · exact p.vacant z ⟨hz, hs⟩
  have hdist : ∀ z w, σ z ≠ z → σ w ≠ w → b (σ z) = b (σ w) → c z = c w → z = w := by
    intro z w hz hw hb hc
    by_cases h₁ : σ z = f <;> by_cases h₂ : σ w = f
    · exact σ.injective (h₁.trans h₂.symm)
    · rw [h₁] at hb
      apply False.elim
      apply hnew
      rw [hb, ← toEnd z h₁, hc]
      exact p.used w ⟨hw, h₂⟩
    · rw [h₂] at hb
      apply False.elim
      apply hnew
      rw [← hb, ← toEnd w h₂, ← hc]
      exact p.used z ⟨hz, h₁⟩
    · exact p.unique z w ⟨hz, h₁⟩ ⟨hw, h₂⟩ hb hc
  refine ⟨hroot, habs, hdist, ?_, ?_, ?_, score_gain hdup hroot habs hdist⟩
  · intro z _ hz
    rwa [toEnd z hz]
  · exact fun z hz hs ↦ p.step z ⟨hz, hs⟩
  · exact fun z w hz hw h₁ h₂ ↦ p.triangular z w ⟨hz, h₁⟩ ⟨hw, h₂⟩

end Rota.Path
