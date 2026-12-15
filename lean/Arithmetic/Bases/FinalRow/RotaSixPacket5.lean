import Arithmetic.Bases.FinalRow.RotaSixParts

/-! Parity checks for the transformed templates. Candidate masks
are evaluated first. Each equality is then proved by the kernel. -/
namespace Rota.Six.Bits
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def rows20_0 : List Word :=
  [![0,1,2,3,4,5], ![1,0,2,3,4,5]]

theorem rows20_0_pass : batch part20 rows20_0 = eval% (batch part20 rows20_0) := by decide +kernel

def packet20 := rows20_0
theorem packet20_legal : good packet20 = true := by decide +kernel
theorem packet20_pass : batch part20 packet20 = eval% (batch part20 packet20) := by
  simp only [packet20, rows20_0_pass]

end Rota.Six.Bits
