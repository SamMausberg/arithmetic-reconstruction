import Arithmetic.Rank.Circuits.Amplify

/-!
# Sharing objective vertices at the endpoint

Lemma 107.3 only assumes the common kernel bound in a minimal space.
For each private matrix take its image, with the rows induced by the
coordinate projections. A copy with least private rank suffices even
when the number of copies equals the coefficient of the error.
-/

namespace RankGap.Transfer

open Module Graph922 Joint
universe ua ui uk

variable {α : Type ua} {ι : Type ui} {K : Type uk} [Field K] [Fintype α] [Fintype ι]
  {P : SimpleGraph α} {test : α → Prop} {N base cost C k : ℕ}

/-- The common kernel inside the column space of the private fit. -/
def allowedColumns {W : Type*} [AddCommGroup W] [Module K W] (test : α → Prop)
    (v : α → Vertex K (Fin N → K) W) : Submodule K (Reduced v) :=
  ⨅ i, ⨅ (_ : test i), LinearMap.ker (reduce v i).L

def MinimalCharge (P : SimpleGraph α) (test : α → Prop) (ι : Type ui) [Fintype ι]
    (K : Type uk) [Field K] (N base cost C : ℕ) : Prop :=
  ∀ {W : Type (max ua ui uk)} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (v : α → Vertex K (Fin N → K) W), Matches P v →
    base ≤ finrank K (Reduced v) ∧
    finrank K (allowedColumns test v) + cost ≤
      Fintype.card ι * N + C * (finrank K (Reduced v) - base)

theorem minimal_lower (charge : MinimalCharge P test ι K N base cost C)
    (hk : 0 < k) (hc : C ≤ k)
    (M : Blocks (Joint (Fin k) α ι) K N) (hm : FitsGraph (amplify P test ι (Fin k)) M) :
    k * base + cost ≤ M.rank := by
  let v := factor M hm
  have fit : Matches (amplify P test ι (Fin k)) v := factor_matches M hm
  let r := fun i => finrank K (Reduced (inside v i))
  have nz : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨j,_,least⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have hmin := charge (inside v j) (private_fit fit j)
  have floor : base ≤ r j := hmin.1
  have sum : k * r j ≤ ∑ i, r i := by
    have h : (∑ _ : Fin k, r j) ≤ ∑ i, r i := Finset.sum_le_sum least
    simpa using h
  have pay : k * base + C * (r j - base) ≤ k * r j := by
    calc
      _ ≤ k * base + k * (r j - base) :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _
      _ = _ := by rw [← Nat.mul_add, Nat.add_sub_of_le floor]
  have sub : LinearMap.range (surviving v j) ≤ allowedColumns test (inside v j) := by
    rintro _ ⟨x,rfl⟩
    simp only [allowedColumns, Submodule.mem_iInf, LinearMap.mem_ker]
    exact fun i hi => surviving_killed fit j i hi x
  have kept := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (surviving_inj fit j)] at kept
  have loss : finrank K (LinearMap.ker (Joint.compare v j)) + cost ≤
      Fintype.card ι * N + C * (r j - base) := (Nat.add_le_add_right kept _).trans hmin.2
  have dim := comparison_dim (v := v) j
  rw [finrank_pi,Fintype.card_fin,factor_size] at dim
  change (∑ i, r i) + Fintype.card ι * N ≤
    M.rank + finrank K (LinearMap.ker (Joint.compare v j)) at dim
  omega

variable {W U : Type*} [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]
  [FiniteDimensional K W] [FiniteDimensional K U]

theorem minimal_profile (charge : MinimalCharge P test ι K N base cost C)
    (hk : 0 < k) (hc : C ≤ k)
    (v : α → Vertex K (Fin N → K) W) (fit : Matches P v)
    (u : Vertex K U W) (hits : ∀ i, test i → (v i).zeroPair u)
    (dim : finrank K W = base) (rest : finrank K U + cost = Fintype.card ι * N) :
    IsLeast (rankSet K (amplify P test ι (Fin k)) N) (k * base + cost) := by
  constructor
  · obtain ⟨M,hM,b⟩ := amplify_upper (k := k) v fit u hits dim rest
    exact ⟨M,hM,le_antisymm b (minimal_lower charge hk hc M hM)⟩
  · rintro _ ⟨M,hM,rfl⟩
    exact minimal_lower charge hk hc M hM

end RankGap.Transfer
