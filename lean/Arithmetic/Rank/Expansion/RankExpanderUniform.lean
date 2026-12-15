import Arithmetic.Rank.Expansion.RankExpanderFlags
import Mathlib.Topology.Instances.Matrix

/-!
A uniform minor estimate. At each orthonormal frame a suitable minor is
nonzero. If a given index is forbidden as an invariant cut, that fact
persists on a neighbourhood. Compactness supplies a uniform lower bound.
-/

noncomputable section
namespace RankExpander
open Finset Module Filter Topology
open scoped InnerProductSpace

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n r : ℕ}

lemma compact_frames (n : ℕ) : IsCompact {b : Fin n → V | Orthonormal ℂ b} := by
  letI := FiniteDimensional.proper ℂ V
  have hb : IsCompact {b : Fin n → V | ∀ i, b i ∈ Metric.closedBall (0 : V) 1} :=
    isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  refine hb.of_isClosed_subset ?_ ?_
  · simp only [orthonormal_iff_ite,Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_eq ((continuous_apply i).inner (continuous_apply j)) continuous_const
  · intro b hb i
    simpa only [Metric.mem_closedBall,dist_zero_right] using hb.norm_eq_one i |>.le

lemma closed_aligned (U : ι → End ℂ V) (i : Fin n) :
    IsClosed {b : Fin n → V | Aligned U b i} := by
  simp only [Aligned,Set.setOf_forall,Set.setOf_and]
  refine isClosed_iInter fun a => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => IsClosed.inter ?_ ?_
  · exact isClosed_eq ((continuous_apply j).inner
      ((U a).continuous_of_finiteDimensional.comp (continuous_apply k))) continuous_const
  · exact isClosed_eq ((continuous_apply j).inner
      ((U a).adjoint.continuous_of_finiteDimensional.comp (continuous_apply k))) continuous_const

lemma Captures.eventually {U : ι → End ℂ V} {D : ℝ} {b : Fin n → V} {f : Fin r → Fin n}
    (h : Captures U D b f) : ∀ᶠ b' in 𝓝 b, Captures U D b' f := by
  unfold Captures
  apply eventually_all.mpr
  intro i
  by_cases hi : Aligned U b i
  · exact Eventually.of_forall (fun _ _ => h i hi)
  · have he : ∀ᶠ b' in 𝓝 b, ¬ Aligned U b' i :=
      (closed_aligned U i).isOpen_compl.mem_nhds hi
    exact he.mono (fun _ hb hi => (hb hi).elim)

omit [FiniteDimensional ℂ V] in
lemma continuous_rows (X : Submodule ℂ V) (f : Fin r → Fin n) :
    Continuous fun p : (Fin n → V) × (Fin r → X) => ‖(rowMat X p.1 p.2 f).det‖ := by
  apply Continuous.norm
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact ((continuous_apply (f i)).comp continuous_fst).inner
    (continuous_subtype_val.comp ((continuous_apply j).comp continuous_snd))

lemma uniform_of_compact {A : Type*} [TopologicalSpace A] {s : Set A}
    (hc : IsCompact s) (P : A → ℝ → Prop)
    (hm : ∀ x c d, c ≤ d → P x d → P x c)
    (hp : ∀ x ∈ s, ∃ c > 0, ∀ᶠ y in 𝓝 x, P y c) :
    ∃ c > 0, ∀ x ∈ s, P x c := by
  apply hc.induction_on (p := fun t => ∃ c > 0, ∀ x ∈ t, P x c)
  · exact ⟨1,one_pos,by simp⟩
  · rintro s' t hst ⟨c,hc',ht⟩
    exact ⟨c,hc',fun x hx => ht x (hst hx)⟩
  · rintro s' t ⟨c,hc',hs'⟩ ⟨d,hd,ht⟩
    refine ⟨min c d,lt_min hc' hd,?_⟩
    intro x hx
    rcases hx with hx|hx
    · exact hm x _ _ (min_le_left _ _) (hs' x hx)
    · exact hm x _ _ (min_le_right _ _) (ht x hx)
  · intro x hx
    obtain ⟨c,hc',he⟩ := hp x hx
    exact ⟨{y | P y c},mem_nhdsWithin_of_mem_nhds he,c,hc',fun _ h => h⟩

theorem uniform_minor {U : ι → End ℂ V} {D : ℝ} {X : Submodule ℂ V}
    (hd : ∀ Y, Stable U Y → defect X Y ≤ D)
    (hn : finrank ℂ V = n) (hr : finrank ℂ X = r) :
    ∃ c : ℝ, 0 < c ∧ ∀ b : Fin n → V, ∀ q : Fin r → X,
      Orthonormal ℂ b → Orthonormal ℂ q →
      ∃ f, Captures U D b f ∧ c ≤ ‖(rowMat X b q f).det‖ := by
  let P : (Fin n → V) × (Fin r → X) → ℝ → Prop := fun p c =>
    ∃ f, Captures U D p.1 f ∧ c ≤ ‖(rowMat X p.1 p.2 f).det‖
  have hm : ∀ x c d, c ≤ d → P x d → P x c := by
    rintro x c d hcd ⟨f,hf,h⟩
    exact ⟨f,hf,hcd.trans h⟩
  have hc := (compact_frames (V := V) n).prod (compact_frames (V := X) r)
  suffices ∃ c > 0, ∀ x : (Fin n → V) × (Fin r → X),
      x ∈ {b | Orthonormal ℂ b} ×ˢ {q | Orthonormal ℂ q} → P x c by
    obtain ⟨c,hp,hc'⟩ := this
    exact ⟨c,hp,fun b q hb hq => hc' (b,q) ⟨hb,hq⟩⟩
  apply uniform_of_compact hc P hm
  rintro ⟨b,q⟩ ⟨hb,hq⟩
  obtain ⟨f,hf,h⟩ := pointwise_minor hd hn hr hb hq
  obtain ⟨c,hc',hgt⟩ := exists_between (norm_pos_iff.mpr h)
  refine ⟨c,hc',?_⟩
  have h1 : ∀ᶠ p : (Fin n → V) × (Fin r → X) in 𝓝 (b,q), Captures U D p.1 f :=
    continuous_fst.continuousAt.eventually hf.eventually
  have h2 : ∀ᶠ p : (Fin n → V) × (Fin r → X) in 𝓝 (b,q), c < ‖(rowMat X p.1 p.2 f).det‖ :=
    (continuous_rows X f).continuousAt.eventually (lt_mem_nhds hgt)
  exact (h1.and h2).mono fun _ hh => ⟨f,hh.1,hh.2.le⟩

end RankExpander
