import Arithmetic.Bases.Exchanges.RotaTreeScreen

/-!
# The planted flats fund all quotas in one column
-/
noncomputable section
namespace Rota.Girth.Pivot
open Set Matroid
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype α] [Fintype ι] {K : Set (Option ι)}
namespace Reserve

variable (R : Reserve M c P X n d)

include R

omit [Fintype α] in
lemma demands (hK : K ⊆ {o | flag M X P n j o}) : K.ncard ≤ 13*d := by
  let D := {i | ¬ flex M X n j i}
  have hsub : K ⊆ insert none (some '' D) := by
    rintro (_|i) hi
    · exact Or.inl rfl
    have h := hK hi
    exact Or.inr ⟨i,fun he => he.elim h.1.2 h.2,rfl⟩
  have he := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have h₁ : (some '' D).ncard ≤ D.ncard := Set.ncard_image_le
  have h₂ : D.ncard ≤ 12*d := R.count j
  have := R.pos
  omega

omit [Fintype α] in
lemma ample (hK : K ⊆ {o | flag M X P n j o}) :
    4 * (n + 1001*n*K.ncard) ≤ n^2 := by
  have hb : 4*(1+1001*K.ncard) ≤ n := by
    have := R.demands hK
    have := R.big
    have := R.pos
    omega
  rw [sq]
  convert Nat.mul_le_mul_right n hb using 1
  ring

omit [Fintype α] in
lemma planted (hM : M.E = univ) (hK : K ⊆ {o | flag M X P n j o})
    (hp : P i j) : X i j ∈ meet M X j K := by
  refine mem_meet hM R.layout ?_
  exact fun hk => (hK hk).1.1 hp

lemma reserve (hM : M.E = univ) (hK : K ⊆ {o | flag M X P n j o}) :
    1001*n*K.ncard ≤ ((R.F j \ meet M X j K) \ R.Z j).ncard := by
  let H := meet M X j K
  by_cases h₀ : n ≤ ((R.F j ∩ H) \ R.Z j).ncard
  · have hfull : rk M (R.F j ∪ H) = n := R.full j H (fun _ hp => R.planted hM hK hp)
    have hsub := Power.submodular M (R.F j) H
    have hcut : rk M H + K.ncard ≤ n := meet_rank hM R.rank R.layout R.rows hK
    have hgap : K.ncard ≤ rk M (R.F j) - rk M (R.F j ∩ H) := by omega
    have hs := R.spread j _ Set.inter_subset_left (closed_inter hM (R.closed j) (meet_closed hM))
      (R.high j H h₀)
    refine ((Nat.mul_le_mul_left _ hgap).trans hs).trans (Set.ncard_le_ncard ?_)
    exact fun _ hx => ⟨⟨hx.1.1,fun hm => hx.1.2 ⟨hx.1.1,hm⟩⟩,hx.2⟩
  · have hsub : R.F j \ R.Z j ⊆ ((R.F j ∩ H) \ R.Z j) ∪ ((R.F j \ H) \ R.Z j) := by
      intro x hx
      by_cases h : x ∈ H
      · exact Or.inl ⟨⟨hx.1,h⟩,hx.2⟩
      exact Or.inr ⟨⟨hx.1,h⟩,hx.2⟩
    have := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
    have := R.ample hK
    have := R.mass j
    change 1001*n*K.ncard ≤ ((R.F j \ H) \ R.Z j).ncard
    omega

end Reserve
end Rota.Girth.Pivot
