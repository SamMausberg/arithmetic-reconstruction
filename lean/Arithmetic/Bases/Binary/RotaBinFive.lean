import Arithmetic.Bases.Binary.RotaBinPackets
import Arithmetic.Bases.Binary.RotaBinSound
import Arithmetic.Bases.Binary.RotaBinReduce
import Arithmetic.Bases.FinalRow.RotaFieldFive

/-!
# Universal four-row prefix in binary rank five

For every four invertible binary 5 by 5 matrices there are column
permutations making the five complementary covectors independent.
Consequently every fifth basis can then complete the array.
-/

namespace Rota.Field5.Binary
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private theorem identity_decodes : decode ![1,2,4,8,16] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem representatives : ∀ z ∈ reps, ∀ X Y : Mat K,
    X.det ≠ 0 → Y.det ≠ 0 → Prefix 1 (decode z) X Y := by
  intro z hz X Y hx hy
  rw [packet_cover] at hz
  rcases List.mem_cons.mp hz with rfl | hm
  · rw [identity_decodes]
    exact Rota.Field5.universal_prefix hx hy
  obtain ⟨v,_,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  exact check_sound (List.all_eq_true.mp v.sound c hc) hx hy

variable {E Z X Y W : Mat K}

theorem universal_prefix (he : E.det ≠ 0) (hz : Z.det ≠ 0)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) : Prefix E Z X Y :=
  reduce representatives he hz hx hy

theorem arranged (he : E.det ≠ 0) (hz : Z.det ≠ 0)
    (hx : X.det ≠ 0) (hy : Y.det ≠ 0) (hw : W.det ≠ 0) : Arranged E Z X Y W :=
  (universal_prefix he hz hx hy).complete hw

end Rota.Field5.Binary
