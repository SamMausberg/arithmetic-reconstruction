import Arithmetic.Bases.FinalRow.RotaSixTrial
import Arithmetic.Bases.FinalRow.RotaSixNormals
import Arithmetic.Bases.FinalRow.RotaVectorSeven

/-! Three exceptional rows over arbitrary fields. In every dimension
at least four, the last basis can be supplied after all other rows
have been ordered. The first n−3 bases may independently rescale
and permute a common coordinate frame. -/
noncomputable section
namespace Rota.Block
variable {K : Type*} [Field K] {n : ℕ}

set_option maxRecDepth 4000 in
theorem rank_six : Universal 6 K := by
  apply of_plans (I := Six.I)
  intro X Y hx hy
  by_contra h
  apply Six.no_failure (X := X) (Y := Y) _ _ (Six.failure_of_no_plan h)
  · exact hx
  exact hy

theorem all_prefixes (hn : 4 ≤ n) : Universal n K := by
  by_cases he : n = 6
  · subst n; exact rank_six
  exact Seven.universal hn he

theorem universal_last (hn : 4 ≤ n)
    (E : Sq (Fin n) K) (he : E.det ≠ 0)
    (U : Rows n K) (hu : ∀ a, Copies E (U a))
    (X Y : Sq (Fin n) K) (hx : X.det ≠ 0) (hy : Y.det ≠ 0) :
    ∃ (w : Fin (n-3) → Equiv.Perm (Fin n)) (s t : Equiv.Perm (Fin n)),
      ∀ Z : Sq (Fin n) K, Z.det ≠ 0 → ∃ u : Equiv.Perm (Fin n),
        Layout U ![X,Y,Z] w ![s,t,u] :=
  (all_prefixes hn).arrange (by omega) E he U hu X Y hx hy

end Rota.Block
