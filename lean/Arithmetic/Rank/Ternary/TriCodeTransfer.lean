import Arithmetic.Rank.Ternary.TriCodeLists

/-!
# Effective transfers at three

Both outputs are primitive recursive functions of the entire postfix
input, including its dimensions. The raw comparison factor is also
primitive recursive. All conclusions hold in every characteristic.
-/
namespace RankUniversal.Graphs.Three
open RankGap.Graph922 RankGap.Ternary Postfix

def raw (s : Instance) : GraphInput := produce (rawProgram s)
def switch (s : Instance) : GraphInput := produce (switchProgram s)
def factor (s : Instance) : ℕ :=
  Stable.cost * (1 + ((rawProgram s).map Prod.fst).dedup.length)

theorem raw_primitive : Primrec raw := produce_prim.comp rawProgram_prim
theorem switch_primitive : Primrec switch := produce_prim.comp switchProgram_prim

open Primrec in
theorem factor_primitive : Primrec factor :=
  nat_mul.comp (const Stable.cost)
    (nat_add.comp (const 1) (list_length.comp (PR.dedup.comp (PR.map rawProgram_prim fst))))

variable (s : Instance) (K : Type*) [Field K] {N c : ℕ}

theorem factor_eq : factor s = Raw.factor (matrix s) := by
  have hc := ((direct s).lines.map Prod.fst).card (direct s).eqs_inj
  rw [factor,← hc,Raw.factor]
  congr 2
  rw [Raw.size,Fintype.card_sum,Fintype.card_sigma]
  simp only [Fintype.card_fin,Fintype.sum_prod_type,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Fintype.card_prod]
  omega

theorem raw_rank (N : ℕ) :
    rankSet K (graph (raw s)) N = rankSet K (Raw.G (matrix s)) N :=
  ((direct s).rank K N).symm

theorem switch_rank (N : ℕ) :
    rankSet K (graph (switch s)) N = rankSet K (Compile.G (matrix s)) N :=
  ((switched s).rank K N).symm

theorem raw_limits :
    fractionalHaemers K (graph (raw s)) = fractionalHaemers K (Raw.G (matrix s)) := by
  simp only [fractionalHaemers,ratios,raw_rank]

theorem raw_value :
    fractionalHaemers K (graph (raw s)) = 3 ↔ Raw.Approximable (matrix s) K := by
  rw [raw_limits,Raw.rate_three]

theorem switch_value : fractionalHaemers K (graph (switch s)) = 3 := by
  simp only [fractionalHaemers,ratios,switch_rank]
  exact Compile.value _ _

theorem raw_transfer
    (hc : IsLeast {r | ∃ X : Fin (s.1+1) → Matrix (Fin N) (Fin N) K,
      r = NCPoly.rank (matrix s) X} c) :
    ∃ d, IsLeast (rankSet K (graph (raw s)) N) (3*N+d) ∧ d ≤ c ∧ c ≤ factor s * d := by
  rw [raw_rank,factor_eq]
  exact Raw.transfer _ _ hc

theorem switch_transfer (hn : 0 < N)
    (hc : IsLeast {r | ∃ X : Fin (s.1+1) → Matrix (Fin N) (Fin N) K,
      r = NCPoly.rank (matrix s) X} c) :
    IsLeast (rankSet K (graph (switch s)) N) (3*N + if c = 0 then 0 else 1) ∧
    (3*N ∈ rankSet K (graph (switch s)) N ↔ c = 0) := by
  rw [switch_rank]
  exact Compile.transfer _ _ hn hc

theorem raw_membership (N : ℕ) :
    3*N ∈ rankSet K (graph (raw s)) N ↔ Compile.HasSolution (matrix s) K N := by
  rw [raw_rank,Raw.membership]

theorem switch_membership (N : ℕ) :
    3*N ∈ rankSet K (graph (switch s)) N ↔ Compile.HasSolution (matrix s) K N := by
  rw [switch_rank,Compile.membership]

open scoped Classical in
theorem switch_profile (hn : 0 < N) :
    IsLeast (rankSet K (graph (switch s)) N)
      (3*N + if Compile.HasSolution (matrix s) K N then 0 else 1) := by
  rw [switch_rank]
  exact Compile.profile _ _ hn


end RankUniversal.Graphs.Three
