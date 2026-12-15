import Arithmetic.Bases.Paving.DeltaPaveExact

/-! Count obstructing column sets at a given size by conditioning on two of their columns. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

structure Play {α ι : Type*} [Fintype ι] {n : ℕ} (R : Rank α) (B : ι → Set α)
    (A₀ : ι → Fin n → α) : Prop where
  input : Input R B n
  apart : Apart B
  flat : Exact R B
  init : Proper B A₀

abbrev arena {α ι : Type*} {n : ℕ} (B : ι → Set α) (I : Set ι) (A₀ : ι → Fin n → α) :=
  orbit B I univ A₀

def challenge {α ι : Type*} {n : ℕ} (R : Rank α) (Ω : Set (ι → Fin n → α))
    (J : Set (Fin n)) (s : ℕ) :=
  {A ∈ Ω | ∃ S, S.ncard = s ∧ share R A J S}

def level {α ι : Type*} {n : ℕ} (R : Rank α) (Ω : Set (ι → Fin n → α)) (k : ℕ) :=
  {A | ∃ J ∈ subsets univ (k+2), A ∈ challenge R Ω J (n-(k+1))}

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {B : ι → Set α} {R : Rank α} {A A' A₀ : ι → Fin n → α}
    {I D : Set ι} {L J Q : Set (Fin n)} {a b c j l : Fin n} {S : Set α}
    {s k : ℕ}
variable {d bnd : ℕ}

namespace Play
variable (G : Play R B A₀)
include G

omit [Fintype α] in
lemma mem (I : Set ι) : A₀ ∈ arena B I A₀ := ⟨G.init,Off.refl A₀⟩

lemma pos (I : Set ι) : 0 < (arena B I A₀).ncard :=
  (ncard_pos (Set.toFinite _)).mpr ⟨_,G.mem I⟩

lemma level_of_bad (hn : 2 ≤ n) (hA : A ∈ arena B I A₀) (hb : ¬ Ready R A) :
    ∃ k, 1 ≤ k ∧ k ≤ n-2 ∧ A ∈ level R (arena B I A₀) k := by
  obtain ⟨J,S,hj,_,hS,hf⟩ := G.input.obstruction hA.1
    (G.flat.distinct G.input hn hA.1) hb
  have hu := ncard_le_ncard (subset_univ J)
  rw [ncard_univ,Nat.card_fin] at hu
  obtain ⟨T,ht,hc⟩ := exists_subset_card_eq (by omega : n-(J.ncard-2+1) ≤ S.ncard)
  exact ⟨J.ncard-2,by omega,by omega,J,⟨subset_univ _,by omega⟩,
    hA,T,hc,fun j hh ↦ ht.trans (hS j hh)⟩

lemma challenge_bound (hn : 2 ≤ n) (hd : D ⊆ I)
    (ha : a ∈ J) (hb : b ∈ J) (hab : a ≠ b)
    (bound : ∀ A ∈ arena B I A₀, ∀ S : Set α, S.ncard = s → Disjoint S (⋃ i, B i) →
      (fiber R B D (univ \ {a,b}) J A S).ncard ≤ bnd) :
    (n-2).factorial ^ D.ncard * (challenge R (arena B I A₀) J s).ncard ≤
      (n-2).choose s * bnd * (arena B I A₀).ncard := by
  let L := univ \ ({a,b} : Set (Fin n))
  have hc : L.ncard = n-2 := by
    unfold L
    rw [ncard_diff (subset_univ _),
      ncard_univ,Nat.card_fin,ncard_pair hab]
  rw [mul_comm,mul_comm _ (arena B I A₀).ncard,← hc]
  refine G.apart.orbit_compare D L (fun _ h ↦ h.1.1) ?_ ?_
  · intro A hA A' hA'
    exact ⟨hA'.1,hA.1.2.trans (hA'.2.mono hd (subset_univ _))⟩
  intro A hA
  let K := hyper R A a ∩ hyper R A b
  have ht : K.ncard ≤ L.ncard := by
    have h := G.input.inter (G.input.wall hA.1 a) (G.input.wall hA.1 b)
      ((G.flat.distinct G.input hn hA.1).ne hab)
    unfold K
    omega
  have hm : (subsets K s).ncard ≤ L.ncard.choose s :=
    (subsets_card K s).trans_le (Nat.choose_le_choose s ht)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hm)
  refine count_cover (subsets K s) (fiber R B D L J A) ?_ ?_
  · rintro A' ⟨⟨_,S,hs,hJ⟩,hA'⟩
    refine ⟨S,⟨?_,hs⟩,hA',hJ⟩
    have hu (j : Fin n) (hj : j ∈ J) (hl : j ∉ L) : S ⊆ hyper R A j := by
      rw [hyper,hA'.2.column_eq hl]
      exact hJ j hj
    exact subset_inter (hu a ha (by simp [L])) (hu b hb (by simp [L]))
  rintro S ⟨hs,hS⟩
  exact bound _ hA _ hS (G.flat.external hA.1 hab hs)

lemma level_bound (hn : 2 ≤ n) (hd : D ⊆ I) (hc : D.ncard = d)
    (bound : ∀ J : Set (Fin n), J.ncard = k+2 → ∀ a ∈ J, ∀ b ∈ J, a ≠ b →
      ∀ A ∈ arena B I A₀, ∀ S : Set α, S.ncard = n-(k+1) → Disjoint S (⋃ i, B i) →
      (fiber R B D (univ \ {a,b}) J A S).ncard ≤ bnd) :
    (n-2).factorial ^ d * (level R (arena B I A₀) k).ncard ≤
      n.choose (k+2) * (n-2).choose (n-(k+1)) * bnd * (arena B I A₀).ncard := by
  rw [mul_assoc (n.choose (k+2)) _ bnd,mul_assoc (n.choose (k+2)) _ (arena B I A₀).ncard,
    show n.choose (k+2) = (subsets (univ : Set (Fin n)) (k+2)).ncard by
      rw [subsets_card,ncard_univ,Nat.card_fin]]
  refine count_cover_mul _ (fun J ↦ challenge R (arena B I A₀) J (n-(k+1)))
    (fun _ h ↦ h) ?_
  rintro J ⟨_,hj⟩
  obtain ⟨a,ha,b,hb,hab⟩ := two_members (by omega : 2 ≤ J.ncard)
  rw [← hc]
  exact G.challenge_bound hn hd ha hb hab (bound J hj a ha b hb hab)

lemma base_bound (hn : 2 ≤ n) (hi : d ≤ I.ncard) (hd : d ≤ n-(k+1)) :
    (n-2).factorial ^ d * (level R (arena B I A₀) k).ncard ≤
      n.choose (k+2) * (n-2).choose (n-(k+1)) * ((n-(k+2)).factorial ^ d) *
        (arena B I A₀).ncard := by
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq hi
  refine G.level_bound hn hD hc ?_
  intro J hj a _ b _ _ A _ S hs he
  rw [← hj,← hc]
  exact G.flat.fiber_card G.input G.apart he (by omega) _ _ _

end Play
end Rota.Delta.Pave
