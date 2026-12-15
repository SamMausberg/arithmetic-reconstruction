import Arithmetic.Rank.Profiles.RootTransfer

/-! Exact translation of fractional minima and attainment. -/
namespace NCPoly.Graph
open RankGap.Graph922
noncomputable section

variable {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]
  (F : Matrix σ τ (Expr ι)) (K : Type*) [Field K]

theorem translate_div (b c N : ℕ) (hn : 0 < N) :
    ((b*N+c : ℕ) : ℝ) / N = b + (c:ℝ)/N := by
  rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']

theorem from_graph {x : ℝ} (hx : x ∈ ratios K (graph F)) :
    ∃ y ∈ costs K F, (base F : ℝ) + y ≤ x := by
  obtain ⟨N,hn,r,hr,rfl⟩ := hx
  obtain ⟨c,⟨⟨X,hX⟩,_⟩,hc⟩ := Graph.exact F K N
  refine ⟨(c:ℝ)/N, ⟨N,hn,X,by rw [hX]⟩,?_⟩
  rw [← translate_div _ _ _ hn]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc.2 hr)) (Nat.cast_nonneg _)

theorem to_graph {y : ℝ} (hy : y ∈ costs K F) :
    ∃ x ∈ ratios K (graph F), x ≤ (base F : ℝ) + y := by
  obtain ⟨N,hn,X,rfl⟩ := hy
  obtain ⟨c,hc,hg⟩ := Graph.exact F K N
  refine ⟨_,⟨N,hn,_,hg.1,rfl⟩,?_⟩
  rw [translate_div _ _ _ hn]
  exact add_le_add_left (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hc.2 ⟨X,rfl⟩)) (Nat.cast_nonneg _)) _

theorem ratios_nonempty : (ratios K (graph F)).Nonempty := by
  obtain ⟨_,_,hc⟩ := Graph.exact F K 1
  exact ⟨_,1,Nat.one_pos,_,hc.1,rfl⟩

theorem glb {x : ℝ} (hx : IsGLB (costs K F) x) :
    IsGLB (ratios K (graph F)) ((base F:ℝ)+x) := by
  constructor
  · intro a ha
    obtain ⟨y,hy,he⟩ := from_graph F K ha
    exact (add_le_add_left (hx.1 hy) _).trans he
  · intro b hb
    rw [add_comm, ← sub_le_iff_le_add]
    apply hx.2
    intro y hy
    obtain ⟨a,ha,he⟩ := to_graph F K hy
    rw [sub_le_iff_le_add, add_comm]
    exact (hb ha).trans he

theorem value {x : ℝ} (hx : IsGLB (costs K F) x) :
    fractionalHaemers K (graph F) = (base F:ℝ)+x :=
  (glb F K hx).csInf_eq (ratios_nonempty F K)

theorem attained {x : ℝ} (hx : IsGLB (costs K F) x) :
    fractionalHaemers K (graph F) ∈ ratios K (graph F) ↔ x ∈ costs K F := by
  rw [value F K hx]
  constructor
  · intro h
    obtain ⟨y,hy,he⟩ := from_graph F K h
    rwa [le_antisymm (hx.1 hy) (le_of_add_le_add_left he)]
  · intro h
    obtain ⟨a,ha,he⟩ := to_graph F K h
    rwa [← le_antisymm he ((glb F K hx).1 ha)]

theorem unattained {x : ℝ} (hx : IsGLB (costs K F) x) (hne : x ∉ costs K F) :
    fractionalHaemers K (graph F) ∉ ratios K (graph F) :=
  fun h => hne ((attained F K hx).mp h)

end
end NCPoly.Graph
