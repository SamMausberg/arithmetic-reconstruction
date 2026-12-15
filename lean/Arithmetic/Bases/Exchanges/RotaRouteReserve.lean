import Arithmetic.Bases.Exchanges.RotaTreeLists
import Arithmetic.Bases.Exchanges.RotaRouteSpec

/-!
# Extra supply for routing through three auxiliary columns

The tests use the same coordinate flats as for a single swap. A large
intersection is now measured in labels, allowing repetitions of a point.
-/
noncomputable section
namespace Rota.Girth.Four
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} {M : Matroid α} {c : α → ι}
    {X Y Z U V : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ}
    {i j k l r : ι} {S A B T E : Set ι} {H : Set α} {z : α}

variable [Fintype α] [Fintype ι]

structure Reserve (M : Matroid α) (c : α → ι) (P : ι → ι → Prop)
    (X : ι → ι → α) (n d : ℕ) where
  F : ι → Set α
  Z : ι → Set α
  layout : Layout c X
  rows : Fintype.card ι = n
  rank : rk M Set.univ = n
  pos : 0 < d
  big : 100000000*d ≤ n
  closed : ∀ j, Closed M (F j)
  spread : ∀ j, Spread M (F j) (Z j) n d (1000004*n)
  mass : ∀ j, n^2 ≤ 2 * (F j \ Z j).ncard
  high : ∀ j H, n^2 ≤ 5 * ((F j ∩ H) \ Z j).ncard → n-d ≤ rk M (F j ∩ H)
  full : ∀ j H, (∀ i, P i j → X i j ∈ H) → rk M (F j ∪ H) = n
  labelled : ∀ i l, P i l → ∀ j, X i l ∈ Z j
  forbidden : ∀ i j, P i j → ∀ x, c x = i → x ∈ Z j
  count : ∀ j, {i | ¬ Four.flex M X n j i}.ncard ≤ 21*d

variable {K : Set (Option ι)}
namespace Reserve

variable (R : Reserve M c P X n d)

include R

omit [Fintype α] in
lemma demands (hK : K ⊆ {o | Four.mark M X P n j o}) : K.ncard ≤ 22*d := by
  let D := {i | ¬ Four.flex M X n j i}
  have hsub : K ⊆ insert none (some '' D) := by
    rintro (_|i) hi
    · exact Or.inl rfl
    have h := hK hi
    exact Or.inr ⟨i,fun he => he.elim h.1.2 h.2,rfl⟩
  have he := (Set.ncard_le_ncard hsub).trans (Set.ncard_insert_le _ _)
  have h₁ : (some '' D).ncard ≤ D.ncard := Set.ncard_image_le
  have h₂ : D.ncard ≤ 21*d := R.count j
  have := R.pos
  omega

omit [Fintype α] in
lemma ample (hK : K ⊆ {o | Four.mark M X P n j o}) :
    4 * (1000004*n*K.ncard) ≤ n^2 := by
  have hb : 4*(1000004*K.ncard) ≤ n := by
    have := R.demands hK
    have := R.big
    have := R.pos
    omega
  rw [sq]
  convert Nat.mul_le_mul_right n hb using 1
  ring

omit [Fintype α] in
lemma planted (hM : M.E = univ) (hK : K ⊆ {o | Four.mark M X P n j o})
    (hp : P i j) : X i j ∈ meet M X j K := by
  refine mem_meet hM R.layout ?_
  exact fun hk => (hK hk).1.1 hp

lemma reserve (hM : M.E = univ) (hK : K ⊆ {o | Four.mark M X P n j o}) :
    1000004*n*K.ncard ≤ ((R.F j \ meet M X j K) \ R.Z j).ncard := by
  let H := meet M X j K
  by_cases h₀ : n^2 ≤ 5 * ((R.F j ∩ H) \ R.Z j).ncard
  · have hfull : rk M (R.F j ∪ H) = n := R.full j H (fun _ hp => R.planted hM hK hp)
    have hsub := Power.submodular M (R.F j) H
    have hcut : rk M H + K.ncard ≤ n := by
      apply meet_rank hM R.rank R.layout R.rows (P:=P)
      intro o ho
      have h := hK ho
      refine ⟨h.1,fun hs => h.2 ?_⟩
      unfold Sparse at hs
      unfold thin
      omega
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
    change 1000004*n*K.ncard ≤ ((R.F j \ H) \ R.Z j).ncard
    omega

open Pivot.Reserve in
lemma hall (hM : M.E = univ) (hK : K ⊆ {o | Four.mark M X P n j o}) :
    1000003*n*K.ncard ≤
      {a | ∃ o ∈ K, a ∈ available (M:=M) (X:=X) (P:=P) j o}.ncard := by
  by_cases h₀ : K.ncard = 0
  · rw [h₀,mul_zero]; exact Nat.zero_le _
  let H := meet M X j K
  let W := (R.F j \ H) \ R.Z j
  have hw : 1000004*n*K.ncard ≤ W.ncard := R.reserve hM hK
  have hc : (col X j).ncard = n := by
    rw [col,Set.ncard_range_of_injective (layout_inj R.layout j),Nat.card_eq_fintype_card,R.rows]
  have hu : W ⊆ (W \ col X j) ∪ col X j := by
    intro x hx
    by_cases hx' : x ∈ col X j
    · exact Or.inr hx'
    exact Or.inl ⟨hx,hx'⟩
  have he := (Set.ncard_le_ncard hu).trans (Set.ncard_union_le _ _)
  have hu' : 1000003*n*K.ncard ≤ (W \ col X j).ncard := by
    have hn : n ≤ n*K.ncard := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    rw [show 1000004*n*K.ncard = 1000003*n*K.ncard + n*K.ncard by ring] at hw
    omega
  have hsub : W \ col X j ⊆ Function.uncurry X ''
      {a | ∃ o ∈ K, a ∈ available (M:=M) (X:=X) (P:=P) j o} := by
    intro x hx
    obtain ⟨⟨i,l⟩,rfl⟩ := R.layout.1.2 x
    have hl : l ≠ j := by
      intro he
      subst l
      exact hx.2 (mem_col X i j)
    have hf : X i l ∉ R.Z j := hx.1.2
    have hp : ¬ P i j := fun h => hf (R.forbidden i j h _ (R.layout.2 i l))
    have hq : ¬ P i l := fun h => hf (R.labelled i l h j)
    have ho : ¬ ∀ o ∈ K, X i l ∈ screen M X j o := hx.1.1.2
    push Not at ho
    obtain ⟨o,h₁,h₂⟩ := ho
    exact ⟨(i,l),⟨o,h₁,hl,hp,hq,h₂⟩,rfl⟩
  exact hu'.trans ((Set.ncard_le_ncard hsub).trans Set.ncard_image_le)

open Pivot.Reserve in
lemma lists (hM : M.E = univ) :
    ∃ L : ι → Option ι → Set (ι × ι),
    (∀ j o, Four.mark M X P n j o → (L j o).ncard = 1000003*n ∧
      L j o ⊆ available (M:=M) (X:=X) (P:=P) j o) ∧
    ∀ j k k', Four.mark M X P n j k → Four.mark M X P n j k' → k ≠ k' → Disjoint (L j k) (L j k') := by
  choose L hL hdis using fun j => quota {o | Four.mark M X P n j o}
    (available (M:=M) (X:=X) (P:=P) j) (1000003*n) (fun _ h => R.hall hM h)
  exact ⟨L,hL,fun j k k' hk hk' hne => hdis j k hk k' hk' hne⟩

end Reserve
end Rota.Girth.Four
