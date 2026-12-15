import Arithmetic.Rank.Decidability.RankGraphUpper
import Arithmetic.Rank.Decidability.RankSigmaValues

/-!
A minimum profile shifted by bN transfers infima and least elements.
The coding and graph compiler can vary independently of these facts.
-/
namespace RankUniversal.Graphs
open NCPoly RankGap.Graph922
noncomputable section

structure Shift (A B : Set ℝ) (b : ℕ) : Prop where
  down : ∀ x ∈ B, ∃ y ∈ A, (b:ℝ)+y ≤ x
  up : ∀ y ∈ A, ∃ x ∈ B, x ≤ (b:ℝ)+y

namespace Shift
variable {A B : Set ℝ} {b : ℕ} (h : Shift A B b)
include h

theorem glb {x : ℝ} (hx : IsGLB A x) : IsGLB B ((b:ℝ)+x) := by
  constructor
  · intro z hz
    obtain ⟨y,hy,he⟩ := h.down z hz
    exact (add_le_add_left (hx.1 hy) _).trans he
  · intro z hz
    rw [add_comm,←sub_le_iff_le_add]
    refine hx.2 (fun y hy => ?_)
    obtain ⟨w,hw,he⟩ := h.up _ hy
    linarith only [he,hz hw]

theorem least {x : ℝ} : IsLeast A x ↔ IsLeast B ((b:ℝ)+x) := by
  constructor
  · intro hx
    obtain ⟨y,hy,he⟩ := h.up x hx.1
    have hl := (h.glb hx.isGLB).1
    exact ⟨le_antisymm he (hl hy) ▸ hy,hl⟩
  · intro hx
    obtain ⟨y,hy,he⟩ := h.down _ hx.1
    have hlow : x ∈ lowerBounds A := by
      intro z hz
      obtain ⟨w,hw,hh⟩ := h.up _ hz
      linarith only [hh,hx.2 hw]
    have hi : y ≤ x := by linarith only [he]
    exact ⟨le_antisymm hi (hlow hy) ▸ hy,hlow⟩

theorem exists_least : (∃ x, IsLeast A x) ↔ ∃ y, IsLeast B y := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,h.least.mp hx⟩
  · rintro ⟨y,hy⟩
    exact ⟨y-b,h.least.mpr (by rwa [add_sub_cancel])⟩

end Shift

def Profile {I R C V : Type*} [Fintype C] [Fintype V] (K : Type*) [Field K]
    (F : Matrix R C (Expr I)) (G : SimpleGraph V) (b : ℕ) :=
  ∀ n : ℕ, ∃ c : ℕ,
    IsLeast {r | ∃ X : I → Matrix (Fin n) (Fin n) K, r = NCPoly.rank F X} c ∧
    IsLeast (rankSet K G n) (b*n+c)

theorem Profile.shift {I R C V : Type*} [Fintype C] [Fintype V] {K : Type*} [Field K]
    {F : Matrix R C (Expr I)} {G : SimpleGraph V} {b : ℕ}
    (h : Profile K F G b) : Shift (costs K F) (ratios K G) b := by
  have div (c n : ℕ) (hn : 0 < n) :
      ((b*n+c:ℕ):ℝ)/n = (b:ℝ) + (c:ℝ)/n := by
    rw [Nat.cast_add,Nat.cast_mul,add_div,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne']
  constructor
  · rintro _ ⟨n,hn,r,hr,rfl⟩
    obtain ⟨c,⟨⟨X,hX⟩,_⟩,hc⟩ := h n
    refine ⟨(c:ℝ)/n,⟨n,hn,X,by rw [hX]⟩,?_⟩
    rw [←div c n hn]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc.2 hr)) (by positivity)
  · rintro _ ⟨n,hn,X,rfl⟩
    obtain ⟨c,hc,hg⟩ := h n
    refine ⟨_,⟨n,hn,_,hg.1,rfl⟩,?_⟩
    rw [div c n hn]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (hc.2 ⟨X,rfl⟩)) (by positivity)) _

end
end RankUniversal.Graphs
