import Arithmetic.Rank.Profiles.RootCharge
import Arithmetic.Rank.Profiles.RootRealUpper
import Arithmetic.Rank.Profiles.NCCompileRank

/-!
# Finite graph transfer with a unit coefficient

For each finite polynomial matrix a single finite simple graph has block
minimum rank equal to a fixed multiple of the block size plus the minimum
rank of the matrix. All choices precede the field and block size.
-/
namespace NCPoly.Graph
open RankGap RankGap.Decoder RankGap.Transfer RankGap.Graph922 Module
noncomputable section

variable {ι σ τ : Type*} [Fintype ι] [Fintype σ] [Fintype τ]
  (F : Matrix σ τ (Expr ι))

def copies := Layout.error (compile F) (overhead F) 1 + 1

def base := copies F * Fintype.card (Option (Layout.Axis (compile F)))

abbrev Tags := Layout.Label (Var F) (Test F) σ

abbrev Nodes := Joint (Fin (copies F))
  (Private (Layout.Axis (compile F)) (Tags F) (Tags F)) σ

instance (priority := 1100) nodeFintype : Fintype (Nodes F) := inferInstance

def graph : SimpleGraph (Nodes F) :=
  amplify (Layout.board (compile F)).graph (Layout.board (compile F)).test σ (Fin (copies F))

variable (K : Type*) [Field K]

theorem transfer {N c : ℕ}
    (hc : IsLeast {r | ∃ X : ι → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c) :
    IsLeast (rankSet K (graph F) N) (base F * N + c) := by
  let P := compile F
  let B := Layout.board P
  have h : Charge B.graph B.test σ K N (Board.baseline (Layout.Axis P) N)
      c (Layout.error P (overhead F) 1) := by
    apply Layout.charge P (overhead F)
    exact fun A _ he => (hc.2 ⟨recover F A,rfl⟩).trans (compile_lower F A he)
  obtain ⟨X,hX⟩ := hc.1
  obtain ⟨Y,hsat,hidem,_,hcost⟩ := compile_upper F X
  have hk : Layout.error P (overhead F) 1 < copies F := Nat.lt_succ_self _
  have ha := B.upper_projection (fun _ => Y) (fun _ => Y) h hk
    (Layout.exact_assignment P Y hsat) (fun i => Y (P.output i)) hidem
    (fun _ => rfl) (fun _ => rfl) (hcost.trans hX.symm)
  rw [base, Nat.mul_assoc]
  exact ha

omit [Fintype ι] [Fintype σ] in
theorem exists_minimum (N : ℕ) :
    ∃ c, IsLeast {r | ∃ X : ι → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c := by
  classical
  let S := {r | ∃ X : ι → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X}
  have h : ∃ c, c ∈ S := ⟨_,0,rfl⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun r hr => Nat.find_min' h hr⟩

/-- At every block size both minima exist and are attained. -/
theorem exact (N : ℕ) :
    ∃ c, IsLeast {r | ∃ X : ι → Matrix (Fin N) (Fin N) K, r = NCPoly.rank F X} c ∧
      IsLeast (rankSet K (graph F) N) (base F * N + c) := by
  obtain ⟨c,hc⟩ := exists_minimum F K N
  exact ⟨c,hc,transfer F K hc⟩

end
end NCPoly.Graph
