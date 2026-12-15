import Arithmetic.Bases.RankFour.MFourDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Two marked splittings of each row, from ordinary matroid partition. -/
noncomputable section
open Set
namespace Rota.FourSlots
open Delta
variable {α : Type*} {X S U : Set α} {R P B : Rank α} {Q : Fin 4 → Rank α}
    {a b c d : α}

lemma range_four (a b c d : α) : range ![a,b,c,d] = ({a,b,c,d} : Set α) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  simp only [mem_insert_iff,mem_singleton_iff]
  rintro (rfl|rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  exact ⟨3,rfl⟩

lemma inj_of_card (x : Fin 4 → α) (h : (range x).ncard = 4) : Function.Injective x := by
  classical
  have he : Finset.univ.image x = (Set.finite_range x).toFinset := by ext; simp
  have hc : (Finset.univ.image x).card = (Finset.univ : Finset (Fin 4)).card := by
    rw [he,← ncard_coe_finset,Set.Finite.coe_toFinset,h]
    simp
  exact fun a b h ↦ Finset.card_image_iff.mp hc (Finset.mem_univ a) (Finset.mem_univ b) h

lemma split_four [Finite α] (hn : X.ncard = 4)
    (hp : ∀ A, P A ≤ 2) (hb : ∀ A, B A ≤ 2)
    (h : ∀ A ⊆ X, A.ncard ≤ P A + B A) :
    ∃ a b c d, X = {a,b,c,d} ∧ P {a,b} = 2 ∧ B {c,d} = 2 := by
  obtain ⟨S,T,hst,hd,hs,ht⟩ := Rank.partition_two h
  have hc := ncard_union_eq hd
  rw [hst,hn] at hc
  have h₁ : S.ncard = 2 := by have := hp S; have := hb T; omega
  have h₂ : T.ncard = 2 := by omega
  obtain ⟨a,b,_,rfl⟩ := ncard_eq_two.mp h₁
  obtain ⟨c,d,_,rfl⟩ := ncard_eq_two.mp h₂
  exact ⟨a,b,c,d,by rw [← hst,insert_union,singleton_union],hs.trans h₁,ht.trans h₂⟩

lemma second_pair (h : X = {a,b,c,d}) (hn : X.ncard = 4)
    (hU : U ⊆ X) (hu : U.ncard = 2) :
    (U = {a,b} ∧ X \ U = {c,d}) ∨ (U = {c,d} ∧ X \ U = {a,b}) ∨
    (U = {a,c} ∧ X \ U = {b,d}) ∨ (U = {a,d} ∧ X \ U = {b,c}) ∨
    (U = {b,c} ∧ X \ U = {a,d}) ∨ (U = {b,d} ∧ X \ U = {a,c}) := by
  have inj := inj_of_card ![a,b,c,d] (by rw [range_four, ← h, hn])
  have hab : a ≠ b := inj.ne (show (0:Fin 4) ≠ 1 by decide)
  have hac : a ≠ c := inj.ne (show (0:Fin 4) ≠ 2 by decide)
  have had : a ≠ d := inj.ne (show (0:Fin 4) ≠ 3 by decide)
  have hbc : b ≠ c := inj.ne (show (1:Fin 4) ≠ 2 by decide)
  have hbd : b ≠ d := inj.ne (show (1:Fin 4) ≠ 3 by decide)
  have hcd : c ≠ d := inj.ne (show (2:Fin 4) ≠ 3 by decide)
  have diff {u v w z : α} (he : X = {u,v,w,z}) (heu : U = {u,v}) : X \ U = {w,z} := by
    have hi := inj_of_card ![u,v,w,z] (by rw [range_four, ← he, hn])
    have huw : u ≠ w := hi.ne (show (0:Fin 4) ≠ 2 by decide)
    have huz : u ≠ z := hi.ne (show (0:Fin 4) ≠ 3 by decide)
    have hvw : v ≠ w := hi.ne (show (1:Fin 4) ≠ 2 by decide)
    have hvz : v ≠ z := hi.ne (show (1:Fin 4) ≠ 3 by decide)
    rw [he,heu]
    ext t
    simp only [mem_diff,mem_insert_iff,mem_singleton_iff]
    grind
  suffices U = {a,b} ∨ U = {c,d} ∨ U = {a,c} ∨ U = {a,d} ∨ U = {b,c} ∨ U = {b,d} by
    rcases this with he|he|he|he|he|he
    · exact .inl ⟨he, diff h he⟩
    · exact .inr (.inl ⟨he, diff (by rw [h]; ext; simp; tauto) he⟩)
    · exact .inr (.inr (.inl ⟨he, diff (by rw [h]; ext; simp; tauto) he⟩))
    · exact .inr (.inr (.inr (.inl ⟨he, diff (by rw [h]; ext; simp; tauto) he⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨he, diff (by rw [h]; ext; simp; tauto) he⟩))))
    exact .inr (.inr (.inr (.inr (.inr ⟨he, diff (by rw [h]; ext; simp; tauto) he⟩))))
  obtain ⟨u,v,huv,rfl⟩ := ncard_eq_two.mp hu
  rw [h,pair_subset_iff] at hU
  simp only [mem_insert_iff,mem_singleton_iff] at hU
  rcases hU with ⟨h₁|h₁|h₁|h₁,h₂|h₂|h₂|h₂⟩ <;>
    rw [h₁,h₂] at huv ⊢ <;> first | exact (huv rfl).elim | simp [pair_comm]

lemma mark_row [Finite α] (hq : Compatible R Q) (hX : R.Base X) (hn : R univ = 4) :
    ∃ x : Fin 4 → α, range x = X ∧ ∃ s, Mark Q x s := by
  have hc := (R.base_ncard hX).trans hn
  obtain ⟨a,b,c,d,he,h₀,h₁⟩ := split_four hc (hq.small 0) (hq.small 1)
    (fun A ha ↦ (R.subrank hX.2 ha).ge.trans (hq.first A))
  obtain ⟨U,V,huv,hd,h₂,h₃⟩ := Rank.partition_two
    (fun A (ha : A ⊆ X) ↦ (R.subrank hX.2 ha).ge.trans (hq.second A))
  have hsub : U ⊆ X := subset_union_left.trans huv.subset
  have hu : U.ncard = 2 := by
    have := ncard_union_eq hd
    rw [huv,hc] at this
    have := hq.small 2 U
    have := hq.small 3 V
    omega
  have hv : V.ncard = 2 := by have := ncard_union_eq hd; rw [huv,hc] at this; omega
  rw [hu] at h₂
  rw [hv] at h₃
  have hV : X \ U = V := by
    rw [← huv]
    ext t
    simp only [mem_diff,mem_union]
    have : t ∈ U → t ∈ V → False := fun hu hv ↦ Set.disjoint_left.mp hd hu hv
    tauto
  rw [← hV] at h₃
  rcases second_pair he hc hsub hu with ⟨g,h⟩|⟨g,h⟩|⟨g,h⟩|⟨g,h⟩|⟨g,h⟩|⟨g,h⟩ <;>
    rw [g] at h₂ <;> rw [h] at h₃
  · exact ⟨![a,b,c,d], (range_four _ _ _ _).trans he.symm,.same,h₀,h₁,h₂,h₃⟩
  · exact ⟨![a,b,c,d], (range_four _ _ _ _).trans he.symm,.opposite,h₀,h₁,h₂,h₃⟩
  · exact ⟨![a,b,c,d], (range_four _ _ _ _).trans he.symm,.crossed,h₀,h₁,h₂,h₃⟩
  · refine ⟨![a,b,d,c], ?_, .crossed,h₀,?_,h₂,h₃⟩
    · rw [range_four,he,pair_comm d c]
    exact (show Q 1 {d,c} = 2 by rwa [pair_comm])
  · refine ⟨![b,a,c,d], ?_, .crossed,?_,h₁,h₂,h₃⟩
    · rw [range_four,he,insert_comm b a]
    exact (show Q 0 {b,a} = 2 by rwa [pair_comm])
  refine ⟨![b,a,d,c], ?_, .crossed,?_,?_,h₂,h₃⟩
  · rw [range_four,he,insert_comm b a,pair_comm d c]
  · exact (show Q 0 {b,a} = 2 by rwa [pair_comm])
  exact (show Q 1 {d,c} = 2 by rwa [pair_comm])

end Rota.FourSlots
