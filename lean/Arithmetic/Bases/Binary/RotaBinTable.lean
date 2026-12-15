import Arithmetic.Bases.Binary.RotaBinTableDef

/-! Kernel checks for the sparse coefficient table, in groups of 16 words. -/
namespace Rota.Field5.Binary
open Expansion
set_option exponentiation.threshold 150000
set_option maxRecDepth 6000
set_option maxHeartbeats 3000000

private theorem v100 : (block 1 0 0).all fits = true := by decide +kernel
private theorem v101 : (block 1 0 1).all fits = true := by decide +kernel
private theorem v103 : (block 1 0 3).all fits = true := by decide +kernel
private theorem v104 : (block 1 0 4).all fits = true := by decide +kernel
private theorem v120 : (block 1 2 0).all fits = true := by decide +kernel
private theorem v121 : (block 1 2 1).all fits = true := by decide +kernel
private theorem v123 : (block 1 2 3).all fits = true := by decide +kernel
private theorem v124 : (block 1 2 4).all fits = true := by decide +kernel
private theorem v130 : (block 1 3 0).all fits = true := by decide +kernel
private theorem v131 : (block 1 3 1).all fits = true := by decide +kernel
private theorem v133 : (block 1 3 3).all fits = true := by decide +kernel
private theorem v134 : (block 1 3 4).all fits = true := by decide +kernel
private theorem v140 : (block 1 4 0).all fits = true := by decide +kernel
private theorem v141 : (block 1 4 1).all fits = true := by decide +kernel
private theorem v143 : (block 1 4 3).all fits = true := by decide +kernel
private theorem v144 : (block 1 4 4).all fits = true := by decide +kernel
private theorem v200 : (block 2 0 0).all fits = true := by decide +kernel
private theorem v201 : (block 2 0 1).all fits = true := by decide +kernel
private theorem v203 : (block 2 0 3).all fits = true := by decide +kernel
private theorem v204 : (block 2 0 4).all fits = true := by decide +kernel
private theorem v220 : (block 2 2 0).all fits = true := by decide +kernel
private theorem v221 : (block 2 2 1).all fits = true := by decide +kernel
private theorem v223 : (block 2 2 3).all fits = true := by decide +kernel
private theorem v224 : (block 2 2 4).all fits = true := by decide +kernel
private theorem v230 : (block 2 3 0).all fits = true := by decide +kernel
private theorem v231 : (block 2 3 1).all fits = true := by decide +kernel
private theorem v233 : (block 2 3 3).all fits = true := by decide +kernel
private theorem v234 : (block 2 3 4).all fits = true := by decide +kernel
private theorem v240 : (block 2 4 0).all fits = true := by decide +kernel
private theorem v241 : (block 2 4 1).all fits = true := by decide +kernel
private theorem v243 : (block 2 4 3).all fits = true := by decide +kernel
private theorem v244 : (block 2 4 4).all fits = true := by decide +kernel
private theorem v300 : (block 3 0 0).all fits = true := by decide +kernel
private theorem v301 : (block 3 0 1).all fits = true := by decide +kernel
private theorem v303 : (block 3 0 3).all fits = true := by decide +kernel
private theorem v304 : (block 3 0 4).all fits = true := by decide +kernel
private theorem v320 : (block 3 2 0).all fits = true := by decide +kernel
private theorem v321 : (block 3 2 1).all fits = true := by decide +kernel
private theorem v323 : (block 3 2 3).all fits = true := by decide +kernel
private theorem v324 : (block 3 2 4).all fits = true := by decide +kernel
private theorem v330 : (block 3 3 0).all fits = true := by decide +kernel
private theorem v331 : (block 3 3 1).all fits = true := by decide +kernel
private theorem v333 : (block 3 3 3).all fits = true := by decide +kernel
private theorem v334 : (block 3 3 4).all fits = true := by decide +kernel
private theorem v340 : (block 3 4 0).all fits = true := by decide +kernel
private theorem v341 : (block 3 4 1).all fits = true := by decide +kernel
private theorem v343 : (block 3 4 3).all fits = true := by decide +kernel
private theorem v344 : (block 3 4 4).all fits = true := by decide +kernel
private theorem v400 : (block 4 0 0).all fits = true := by decide +kernel
private theorem v401 : (block 4 0 1).all fits = true := by decide +kernel
private theorem v403 : (block 4 0 3).all fits = true := by decide +kernel
private theorem v404 : (block 4 0 4).all fits = true := by decide +kernel
private theorem v420 : (block 4 2 0).all fits = true := by decide +kernel
private theorem v421 : (block 4 2 1).all fits = true := by decide +kernel
private theorem v423 : (block 4 2 3).all fits = true := by decide +kernel
private theorem v424 : (block 4 2 4).all fits = true := by decide +kernel
private theorem v430 : (block 4 3 0).all fits = true := by decide +kernel
private theorem v431 : (block 4 3 1).all fits = true := by decide +kernel
private theorem v433 : (block 4 3 3).all fits = true := by decide +kernel
private theorem v434 : (block 4 3 4).all fits = true := by decide +kernel
private theorem v440 : (block 4 4 0).all fits = true := by decide +kernel
private theorem v441 : (block 4 4 1).all fits = true := by decide +kernel
private theorem v443 : (block 4 4 3).all fits = true := by decide +kernel
private theorem v444 : (block 4 4 4).all fits = true := by decide +kernel

private theorem all_checked :
    (domain 0).all (fun a ↦ (domain 1).all (fun b ↦ (domain 2).all
      (fun c ↦ (block a b c).all fits))) = true := by
  rw [show domain 0 = [1,2,3,4] by decide]
  simp only [show domain 1 = [0,2,3,4] by decide, show domain 2 = [0,1,3,4] by decide,
    List.all_cons,List.all_nil,Bool.and_true,
    v100,v101,v103,v104,v120,v121,v123,v124,v130,v131,v133,v134,v140,v141,v143,v144,v200,v201,v203,v204,v220,v221,v223,v224,v230,v231,v233,v234,v240,v241,v243,v244,v300,v301,v303,v304,v320,v321,v323,v324,v330,v331,v333,v334,v340,v341,v343,v344,v400,v401,v403,v404,v420,v421,v423,v424,v430,v431,v433,v434,v440,v441,v443,v444]

theorem sparse_cert {z : Idx → ℕ} {p w : Word} (hw : w ∈ choices z p) :
    code w = xorL (sparse w) unit := by
  simp only [choices,tuples,List.mem_flatMap,List.mem_map] at hw
  obtain ⟨a,ha,b,hb,c,hc,d,hd,e,he,rfl⟩ := hw
  have ht {i x : Idx} (hx : x ∈ support (z (p i)) i) : x ∈ domain i := by
    obtain ⟨h₁,h₂⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨h₁,(Bool.and_eq_true_iff.mp h₂).1⟩
  have h₀ := List.all_eq_true.mp all_checked a (ht ha)
  have h₁ := List.all_eq_true.mp h₀ b (ht hb)
  have h₂ := List.all_eq_true.mp h₁ c (ht hc)
  have h₃ : (![a,b,c,d,e] : Word) ∈ block a b c :=
    List.mem_flatMap.mpr ⟨d,ht hd,List.mem_map.mpr ⟨e,ht he,rfl⟩⟩
  exact of_decide_eq_true (List.all_eq_true.mp h₂ _ h₃)

end Rota.Field5.Binary
