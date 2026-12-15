import Arithmetic.Bases.Exchanges.RotaTreeQuota
import Arithmetic.Bases.Exchanges.RotaTreeHall

/-!
# From rank reserves to disjoint lists of donor cells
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

def available (j : ι) (o : Option ι) : Set (ι × ι) :=
  {a | a.2 ≠ j ∧ ¬ P a.1 j ∧ ¬ P a.1 a.2 ∧ X a.1 a.2 ∉ screen M X j o}

include R

lemma hall (hM : M.E = univ) (hK : K ⊆ {o | flag M X P n j o}) :
    1000*n*K.ncard ≤
      {a | ∃ o ∈ K, a ∈ available (M:=M) (X:=X) (P:=P) j o}.ncard := by
  by_cases h₀ : K.ncard = 0
  · rw [h₀,mul_zero]; exact Nat.zero_le _
  let H := meet M X j K
  let W := (R.F j \ H) \ R.Z j
  have hw : 1001*n*K.ncard ≤ W.ncard := R.reserve hM hK
  have hc : (col X j).ncard = n := by
    rw [col,Set.ncard_range_of_injective (layout_inj R.layout j),Nat.card_eq_fintype_card,R.rows]
  have hu : W ⊆ (W \ col X j) ∪ col X j := by
    intro x hx
    by_cases hx' : x ∈ col X j
    · exact Or.inr hx'
    exact Or.inl ⟨hx,hx'⟩
  have he := (Set.ncard_le_ncard hu).trans (Set.ncard_union_le _ _)
  have hu' : 1000*n*K.ncard ≤ (W \ col X j).ncard := by
    have hn : n ≤ n*K.ncard := le_mul_of_one_le_right (Nat.zero_le _) (by omega)
    rw [show 1001*n*K.ncard = 1000*n*K.ncard + n*K.ncard by ring] at hw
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

lemma offers (hM : M.E = univ) : ∃ L, Offers M X P n L := by
  choose L hL hdis using fun j => quota {o | flag M X P n j o}
    (available (M:=M) (X:=X) (P:=P) j) (1000*n) (fun _ h => R.hall hM h)
  refine ⟨L,⟨fun j o h => (hL j o h).1,
    fun j o h i l hl => ((hL j o h).2 hl).1,
    fun j k k' hk hk' hne => hdis j k hk k' hk' hne⟩,
    fun j o h i l hl => ((hL j o h).2 hl).2⟩

end Reserve
end Rota.Girth.Pivot
