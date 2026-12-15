import Arithmetic.Bases.Paving.DeltaPaveLevels
import Arithmetic.Bases.Paving.DeltaPaveWords

/-! Four movable rows in rank five. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave

variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {B : ι → Set α} {R : Rank α} {A A' A₀ : ι → Fin n → α}
    {I D : Set ι} {L J Q : Set (Fin n)} {a b c j l : Fin n} {S : Set α}
    {s k : ℕ}

omit [Fintype ι] [Fintype α] in
lemma Off.rigid (h : Off D L A A') (hA : Proper B A) (hA' : Proper B A')
    (hl : L.ncard ≤ 1) : A = A' := by
  funext i j
  by_cases hj : j ∈ L
  · obtain ⟨k,hk,he⟩ := h.row_sub hA hA' i ⟨j,hj,rfl⟩
    obtain rfl := (ncard_le_one_iff (Set.toFinite _)).mp hl hj hk
    exact he.symm
  exact h i j (.inr hj)

namespace Exact
open Words

lemma five_card (X : Input R B n) (E : Exact R B) (hn : n = 5)
    (hA₀ : Proper B A₀) (he : Disjoint S (⋃ i, B i))
    (hl : L.ncard = 3) (hj : 2 ≤ (J ∩ L).ncard) {d : ℕ}
    (hd : S.ncard + d = 4) :
    ∃ (C : Set (ι → α)) (U : ι → Set α), Model C U d ∧ (fiber R B D L J A₀ S).ncard ≤ (edges C).ncard := by
  let T := fiber R B D L J A₀ S
  let C := {f | ∃ A ∈ T, ∃ j ∈ J ∩ L, f = word A j}
  let U (i : ι) := A₀ i '' L
  obtain ⟨c,hc,l,hl',hcl⟩ := two_members hj
  refine ⟨C,U,⟨by have := X.rows; omega,?_,?_,?_⟩,?_⟩
  · intro i
    unfold U
    rw [ncard_image_of_injective _ (hA₀.inj i),hl]
  · rintro _ ⟨A,hA,j,hj,rfl⟩ i
    unfold U
    rw [hA.1.2.row_image hA₀ hA.1.1 i]
    exact ⟨j,hj.2,rfl⟩
  · rintro _ ⟨A,hA,j,hj,rfl⟩ _ ⟨A',hA',j',hj',rfl⟩ hne
    have hv := E.distance X hA.1.1 hA'.1.1 he (hA.2 _ hj.1) (hA'.2 _ hj'.1) hne
    unfold agree
    omega
  refine ncard_le_ncard_of_injOn (fun A ↦ (word A c,word A l)) ?_ ?_
  · intro A hA
    exact ⟨⟨A,hA,c,hc,rfl⟩,⟨A,hA,l,hl',rfl⟩,fun i h ↦ hcl ((hA.1.1.inj i) h).symm⟩
  intro A hA A' hA' h
  obtain ⟨hc',hl''⟩ := Prod.mk.inj h
  have ho : Off D (L \ {c,l}) A A' := by
    intro i j hh
    by_cases hj : j ∈ ({c,l} : Set (Fin n))
    · rcases hj with rfl|hj
      · exact congrFun hc' i
      rw [show j = l from hj]
      exact congrFun hl'' i
    refine (hA.1.2.symm.trans hA'.1.2) _ _ (hh.imp id ?_)
    exact fun hf hL ↦ hf ⟨hL,hj⟩
  apply ho.rigid hA.1.1 hA'.1.1
  have hs : ({c,l} : Set (Fin n)) ⊆ L := by
    rintro _ (rfl|h')
    · exact hc.2
    exact h'.symm ▸ hl'.2
  rw [ncard_diff hs,ncard_pair hcl,hl]

end Exact

namespace Play

variable (G : Play R B A₀)
include G

lemma five_bound (hn : n = 5) (hi : I.ncard = 4) (hk : k = 2 ∨ k = 3)
    {d bnd : ℕ} (hd : d = k)
    (h : ∀ (C : Set (ι → α)) U, Words.Model C U d → (Words.edges C).ncard ≤ bnd) :
    (n-2).factorial ^ 4 * (level R (arena B I A₀) k).ncard ≤
      n.choose (k+2) * (n-2).choose (n-(k+1)) * bnd * (arena B I A₀).ncard := by
  refine G.level_bound (by omega) Subset.rfl hi ?_
  intro J hj a ha b hb hab A hA S hs he
  have hl : (univ \ ({a,b} : Set (Fin n))).ncard = 3 := by
    rw [ncard_diff (subset_univ _),ncard_univ,Nat.card_fin,ncard_pair hab,hn]
  have hq : 2 ≤ (J ∩ (univ \ ({a,b} : Set (Fin n)))).ncard := by
    have hc : ({a,b} : Set (Fin n)) ⊆ J := insert_subset ha (singleton_subset_iff.mpr hb)
    have ht : J ∩ (univ \ {a,b}) = J \ {a,b} := by ext; simp
    rw [ht,ncard_diff hc,ncard_pair hab,hj]
    omega
  obtain ⟨C,U,hmodel,hc⟩ := G.flat.five_card (D:=I) G.input hn hA.1 he hl hq
    (by omega : S.ncard + d = 4)
  exact hc.trans (h C U hmodel)

lemma five (hn : n = 5) (hi : I.ncard = 4) :
    ∃ A ∈ arena B I A₀, Ready R A := by
  let Ω := arena B I A₀
  let E := level R Ω
  have h₁ : 27 * (E 1).ncard ≤ 10 * Ω.ncard := by
    have h := G.base_bound (by omega) (by omega : 3 ≤ I.ncard) (by omega : 3 ≤ n-(1+1))
    subst n
    change 216 * (E 1).ncard ≤ 80 * Ω.ncard at h
    omega
  have h₂ : 1296 * (E 2).ncard ≤ 270 * Ω.ncard := by
    have h := G.five_bound hn hi (.inl rfl) rfl (fun _ _ h ↦ h.edges2)
    subst n
    exact h
  have h₃ : 1296 * (E 3).ncard ≤ 507 * Ω.ncard := by
    have h := G.five_bound hn hi (.inr rfl) rfl (fun _ _ h ↦ h.edges3)
    subst n
    exact h
  by_contra! hb
  have hh : Ω ⊆ E 1 ∪ E 2 ∪ E 3 := by
    intro A hA
    obtain ⟨k,hk,hu,he⟩ := G.level_of_bad (by omega) hA (hb A hA)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl|rfl|rfl
    · exact .inl (.inl he)
    · exact .inl (.inr he)
    exact .inr he
  have hp : 0 < Ω.ncard := G.pos _
  have := ncard_le_ncard hh
  have := ncard_union_le (E 1) (E 2)
  have := ncard_union_le (E 1 ∪ E 2) (E 3)
  omega

end Play
end Rota.Delta.Pave
