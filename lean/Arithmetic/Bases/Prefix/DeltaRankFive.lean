import Arithmetic.Bases.Prefix.DeltaFiveMain
import Arithmetic.Bases.RankFour.JunoBridge
import Arithmetic.Bases.RankFour.JunoComplete

/-!
# Rank five with two repeated bases

This combines the three-lift obstruction, simultaneous pair completion,
the two-basis lemma and the assembly argument. The input bases may overlap.
-/
open Set
namespace Rota.Delta

theorem Rank.rank_five {α : Type*} [Finite α] (M : Rank α) {E X Y Z : Set α}
    (hn : M univ = 5) (he : M.Base E) (hx : M.Base X) (hy : M.Base Y) (hz : M.Base Z) :
    ∃ a b x y z : Fin 5 → α, range a = E ∧ range b = E ∧ b = a ∘ Five.pattern ∧ range x = X ∧
      range y = Y ∧ range z = Z ∧ ∀ j, M {a j,b j,x j,y j,z j} = 5 :=
  M.rank_five_of (Juno.bridge_verified α) (Juno.complete_verified α) hn he hx hy hz

end Rota.Delta
