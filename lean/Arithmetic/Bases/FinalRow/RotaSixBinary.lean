import Arithmetic.Bases.FinalRow.ProjectorFlat
import Arithmetic.Bases.FinalRow.RotaSixCore
import Arithmetic.Bases.FinalRow.RotaSixEdge

/-! Rigidity rules out the parity equations. -/
noncomputable section
namespace Rota.Six
open Bits

variable {K : Type*} [Field K]

def edgeSystem (X : Mat K) (F : Frame K)
    (h : ∀ b i j, i ≠ j → energy X (F.proj b) i j = energy X (F.proj b) 0 1) :
    Rota.Projectors.System I K where
  x := F.x
  u := F.u
  h := ratio X
  w := fun b => energy X (F.proj b) 0 1
  dual := F.dual
  complete := F.complete
  eqn b i j hij := (h b i j hij).symm

theorem binary_case (h2 : (2 : K) = 0) (hv : Verdict K) (hp : target.isSome)
    {X Y : Mat K} (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (h : Failure X Y) : False := by
  let F := Frame.ofMatrix Y hy
  have he : ∀ b i j, i ≠ j → energy X (F.proj b) i j = energy X (F.proj b) 0 1 := by
    intro b
    exact edge_constant (chain h2 hv hp hx (all_core h2 (obtain_relations hy h b)))
  have hz : (Fintype.card I : K) = 0 := by
    rw [Fintype.card_fin]
    norm_num
    linear_combination 3 * h2
  exact (edgeSystem X F he).obstruction (by decide) hz

end Rota.Six
