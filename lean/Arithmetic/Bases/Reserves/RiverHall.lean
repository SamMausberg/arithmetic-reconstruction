import Arithmetic.Bases.Reserves.RiverExecute
import Arithmetic.Bases.Reserves.RiverSeeds
import Arithmetic.Bases.Exchanges.RotaTreeHall

/-!
# Paying for 27n cells per request

A large family of screens in one column has intersection too small to
obstruct Hall. A smaller family is funded by the selected common flat.
Only requested positions of the source column can fall outside the meet.
-/
noncomputable section
namespace Rota.Girth.River
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {X : ι → ι → α} {P : ι → ι → Prop} {n d : ℕ} {j : ι}
    {K : Set (Option ι)} {H : Set α}

def available (M : Matroid α) (P : ι → ι → Prop) (X : ι → ι → α)
    (j : ι) (o : Option ι) : Set (ι × ι) :=
  {a | a.2 ≠ j ∧ ¬ P a.1 j ∧ ¬ P a.1 a.2 ∧ X a.1 a.2 ∉ screen M X j o}

def offers (M : Matroid α) (P : ι → ι → Prop) (X : ι → ι → α)
    (j : ι) (K : Set (Option ι)) := {a | ∃ o ∈ K, a ∈ available M P X j o}

omit [Fintype α] [Fintype ι] in
lemma mem_offers {i l : ι} (hl : l ≠ j) (hp : ¬ P i j) (hp' : ¬ P i l)
    (ho : X i l ∉ meet M X j K) : (i,l) ∈ offers M P X j K := by
  by_contra hn
  exact ho fun o h ↦ by_contra fun hh ↦ hn ⟨o,h,hl,hp,hp',hh⟩

lemma Broad.high (h : Broad M P n d) (hh : n - d ≤ H.ncard) : n-d ≤ rk M H := by
  obtain ⟨U,hU,hu⟩ := Set.exists_subset_card_eq hh
  rw [← hu, ← rk_of_indep (h.girth U hu.le)]
  exact rk_mono M hU

lemma Broad.meet_rank (h : Broad M P n d) (hX : Layout c X)
    (hK : K ⊆ {o | demand M X P n j o}) : rk M (meet M X j K) + K.ncard ≤ n :=
  Pivot.meet_rank h.ground h.rank hX h.rows (fun _ hi ↦ flag_of_demand (hK hi))

lemma Broad.large_hall (h : Broad M P n d) (hX : Layout c X)
    (hK : K ⊆ {o | demand M X P n j o}) (hk : d < K.ncard) :
    27*n*K.ncard ≤ (offers M P X j K).ncard := by
  let H := meet M X j K
  have hl : H.ncard < n-d := by
    by_contra! he
    have hm : rk M H + K.ncard ≤ n := h.meet_rank hX hK
    have := h.high he
    omega
  let W := Function.uncurry X '' offers M P X j K
  have hw : W.ncard ≤ (offers M P X j K).ncard := Set.ncard_image_le
  have hc : (univ \ (H ∪ W)).ncard ≤ (({j} : Set ι).ncard + 2*d)*n := by
    refine column_budget hX h.rows _ {j} ?_
    intro l hlj
    rw [two_mul]
    refine (ncard_le_ncard ?_).trans (union_bound (h.freeze j) (h.freeze l))
    intro i hi
    by_contra hn
    exact hi.2 (Or.inr ⟨(i,l),mem_offers hlj (fun he ↦ hn (Or.inl he))
      (fun he ↦ hn (Or.inr he)) (fun he ↦ hi.2 (Or.inl he)),rfl⟩)
  rw [ncard_singleton] at hc
  have ht := ncard_diff_add_ncard_of_subset (subset_univ (H ∪ W))
  rw [ncard_univ,Nat.card_eq_fintype_card,h.labels] at ht
  have hu := ncard_union_le H W
  have hb := h.count hX j hK
  have h' : 27*K.ncard + 2*d + 2 ≤ n := by have := h.many; have := h.large; omega
  have hp : H.ncard ≤ n := by omega
  nlinarith only [hc,ht,hu,hw,hp,Nat.mul_le_mul_right n h']

variable {D : PlantedData n d 0 (28*n) M c}

lemma Broad.paid (h : Broad M D.P n d) (hX : Best M c D.A D.P X)
    (hK : K ⊆ {o | demand M X D.P n j o}) (hk : K.ncard ≤ d)
    (hmass : (27*d+1)*n ≤ (D.F j \ D.Z j).ncard) :
    27*n*K.ncard + K.ncard ≤ ((D.F j \ meet M X j K) \ D.Z j).ncard := by
  let H := meet M X j K
  by_cases h₀ : n-d ≤ ((D.F j ∩ H) \ D.Z j).ncard
  · have hfull : rk M (D.F j ∪ H) = n := by
      apply Power.spanning h.ground h.rank D j
      intro i hi
      rw [← hX.fixed i j hi]
      exact mem_meet h.ground hX.layout (fun hk ↦ (hK hk).1.1 hi)
    have hsub := Power.submodular M (D.F j) H
    have hcut : rk M H + K.ncard ≤ n := h.meet_rank hX.layout hK
    have hgap : K.ncard ≤ rk M (D.F j) - rk M (D.F j ∩ H) := by omega
    have hhi := h.high (h₀.trans (ncard_le_ncard Set.diff_subset))
    have hs := D.spread j _ Set.inter_subset_left
      (closed_inter h.ground (D.closed j) (meet_closed h.ground)) hhi
    refine le_trans ?_ (((Nat.mul_le_mul_left _ hgap).trans hs).trans
      (Set.ncard_le_ncard (show (D.F j \ (D.F j ∩ H)) \ D.Z j ⊆ (D.F j \ H) \ D.Z j from
        fun _ hx ↦ ⟨⟨hx.1.1,fun he ↦ hx.1.2 ⟨hx.1.1,he⟩⟩,hx.2⟩)))
    nlinarith only [Nat.mul_le_mul_right K.ncard h.large]
  have hsub : D.F j \ D.Z j ⊆ ((D.F j ∩ H) \ D.Z j) ∪ ((D.F j \ H) \ D.Z j) := by
    intro x hx
    by_cases he : x ∈ H
    · exact Or.inl ⟨⟨hx.1,he⟩,hx.2⟩
    exact Or.inr ⟨⟨hx.1,he⟩,hx.2⟩
  have ht := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le _ _)
  change 27*n*K.ncard + K.ncard ≤ ((D.F j \ H) \ D.Z j).ncard
  have hh : ((D.F j ∩ H) \ D.Z j).ncard + d ≤ n := by omega
  nlinarith only [hh,ht,hmass,hk,Nat.mul_le_mul_left n hk]

lemma Broad.small_hall (h : Broad M D.P n d) (hX : Best M c D.A D.P X)
    (hK : K ⊆ {o | demand M X D.P n j o}) (hk : K.ncard ≤ d)
    (hmass : (27*d+1)*n ≤ (D.F j \ D.Z j).ncard) :
    27*n*K.ncard ≤ (offers M D.P X j K).ncard := by
  let W := (D.F j \ meet M X j K) \ D.Z j
  let A := Function.uncurry X '' offers M D.P X j K
  let I := {i | some i ∈ K}
  let B := (fun i ↦ X i j) '' I
  have hi : B.ncard ≤ K.ncard := by
    refine (Set.ncard_image_le (s:=I) (f:=fun i ↦ X i j)).trans ?_
    rw [← Set.ncard_image_of_injective I (Option.some_injective ι)]
    exact ncard_le_ncard (by rintro _ ⟨i,hi,rfl⟩; exact hi)
  have hsub : W ⊆ A ∪ B := by
    intro x hx
    obtain ⟨⟨i,l⟩,rfl⟩ := hX.layout.1.2 x
    by_cases hl : l = j
    · subst l
      exact Or.inr ⟨i,by_contra fun hn ↦ hx.1.2 (mem_meet h.ground hX.layout hn),rfl⟩
    have hp : ¬ D.P i j := fun he ↦ hx.2 (D.forbidden i j he _ (hX.layout.2 i l))
    have hp' : ¬ D.P i l := by
      intro he
      apply hx.2
      change X i l ∈ D.Z j
      rw [hX.fixed i l he]
      exact D.labelled i l he _
    exact Or.inl ⟨(i,l),mem_offers hl hp hp' hx.1.2,rfl⟩
  have he := ((h.paid hX hK hk hmass).trans (ncard_le_ncard hsub)).trans (ncard_union_le _ _)
  have ha : A.ncard ≤ (offers M D.P X j K).ncard := Set.ncard_image_le
  omega

lemma Broad.choices (h : Broad M D.P n d) (hX : Best M c D.A D.P X)
    (hmass : ∀ j, (27*d+1)*n ≤ (D.F j \ D.Z j).ncard) :
    ∃ L, Choices M X D.P n L := by
  have hall (j : ι) (K : Set (Option ι)) (hK : K ⊆ {o | demand M X D.P n j o}) :
      27*n*K.ncard ≤ (offers M D.P X j K).ncard := by
    rcases le_or_gt K.ncard d with hk|hk
    · exact h.small_hall hX hK hk (hmass j)
    exact h.large_hall hX.layout hK hk
  choose L hL hdis using fun j ↦ quota {o | demand M X D.P n j o}
    (available M D.P X j) (27*n) (hall j)
  refine ⟨L,⟨fun j o h ↦ (hL j o h).1,
    fun j o h i l hl ↦ ((hL j o h).2 hl).1,
    fun j k k' hk hk' hne ↦ hdis j k hk k' hk' hne⟩,
    fun j o h i l hl ↦ ((hL j o h).2 hl).2⟩

end Rota.Girth.River
