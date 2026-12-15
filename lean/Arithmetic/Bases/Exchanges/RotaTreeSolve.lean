import Arithmetic.Bases.Exchanges.RotaTreeLists
import Arithmetic.Bases.Exchanges.RotaTreeExecution

/-!
# A sufficient condition for an entire square packing
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype α] [Fintype ι]

theorem solve_reserve (alloc : Allocation ι) (h : Boundary M c P X n)
    (R : Reserve M c P X n d) (hX : Best M c X P X) : Solved M c := by
  obtain ⟨L,hL⟩ := R.offers h.ground
  exact h.finish alloc hL R.rows (by have := R.pos; have := R.big; omega) hX

theorem solve_planting {A : ι → ι → α} (alloc : Allocation ι) (hA : Layout c A)
    (plants : ∀ X, Best M c A P X → Boundary M c P X n ∧ Nonempty (Reserve M c P X n d)) :
    Solved M c := by
  obtain ⟨X,hX⟩ := exists_best M P hA
  obtain ⟨h,⟨R⟩⟩ := plants X hX
  exact solve_reserve alloc h R ⟨hX.layout,fun _ _ _ => rfl,
    fun Y hY hf => hX.max Y hY (fixes_chain hX.fixed hf)⟩

end Rota.Girth.Pivot
