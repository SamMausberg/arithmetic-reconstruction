import Arithmetic.Bases.RepeatedPoints.RotaFullBufferFill

/-! Verify the multiplicity bounds and combine the active and buffer actions.
An unmarked heavy point is never reserved. Its use therefore comes either
from the small family of active rows or from a successful buffer toss. -/

noncomputable section
open scoped Classical
open Set Rota.Girth
namespace Rota.Full

variable {β ι : Type*} [Fintype β] [Fintype ι]
    {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}

namespace Pick
variable (X : Config M B n d L h k m) (Y : Template X)
    {Z : Action β ι L h} {g : ι × β → Bool} {Q : ι → Set β}

def activeRows : Set ι := {i | ∃ r, i ∈ X.A r}

lemma count_active (S T : Set ι) (h : S ⊆ activeRows X ∪ T) :
    (S.ncard:ℝ) ≤ (L:ℝ)*m + T.ncard := by
  have h₁ : S.ncard ≤ (activeRows X).ncard + T.ncard :=
    (ncard_le_ncard h).trans (ncard_union_le _ _)
  have h₂ : ((activeRows X).ncard:ℝ) ≤ (L:ℝ)*m := by
    calc
      _ ≤ ∑ r, ((X.A r).ncard:ℝ) := cover_card _ X.A (fun _ hi ↦ hi)
      _ ≤ ∑ _r : Fin L, (m:ℝ) := Finset.sum_le_sum fun r _ ↦ by
        exact_mod_cast (ncard_le_ncard (X.flats.retained r)).trans_eq (X.groups.count r)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  have h₃ : (S.ncard:ℝ) ≤ (activeRows X).ncard + (T.ncard:ℝ) := by exact_mod_cast h₁
  linarith only [h₂,h₃]

lemma origin (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    {i : ι} {p : β} {s : Block L h} (hh : p ∈ heavy B n k) (hw : p ∉ X.W)
    (hb : p ∈ B i) (hz : augment X Z Q i p = some s) :
    i ∈ activeRows X ∨ i ∈ tested g p (byBuffer X p s) := by
  unfold augment at hz
  split at hz
  · rename_i hp
    rcases hp with hp|hp
    · rcases hp with hd|hW
      · exact False.elim (hw (X.flats.heavy_reserve i ⟨hd,hh⟩))
      · exact False.elim (hw hW.2)
    · exact Or.inr ⟨⟨Option.some.inj hz,hb⟩,(H.subset i hp).2⟩
  · exact Or.inl ⟨s.1.1,(ha.allowed i p s hz).2.1⟩

lemma augment_sparse (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (p : β) (hh : p ∈ heavy B n k) (hw : p ∉ X.W) :
    L^150*(used B (augment X Z Q) p).ncard ≤ freq B p := by
  refine sparse_bound X.par hh (H.total p) (count_active X _ _ ?_)
  rintro i ⟨hb,hn⟩
  obtain ⟨s,hz⟩ := Option.ne_none_iff_exists'.mp hn
  rcases origin X Y ha H hh hw hb hz with h|h
  · exact Or.inl h
  · exact Or.inr ⟨hb,h.2⟩

lemma augment_light (ha : Active X Y Z) (H : BufferChoice X Y Z g Q)
    (p : β) (hw : p ∉ X.W) (s : Block L h) :
    10^7*freq (fun i ↦ placed B (augment X Z Q) i s) p ≤ X.size s := by
  by_cases hh : p ∈ heavy B n k
  · have h₁ : k*(byBuffer X p s).ncard ≤ 2*n :=
      (X.groups.few p hh s).trans (Nat.mul_le_mul_left _ (X.freq_le p))
    refine light_bound X.par (size_lower X s) h₁ (H.group p s) (count_active X _ _ ?_)
    exact fun _ h ↦ origin X Y ha H hh hw h.1 h.2
  · have h₁ : k^2*freq B p ≤ n := (lt_of_not_ge hh).le
    refine le_trans ?_ (small_point_bound X.par (size_lower X s) h₁)
    refine Nat.mul_le_mul_left _ (ncard_le_ncard ?_)
    exact fun _ h ↦ h.1

end Pick

open Pick

theorem special (X : Config M B n d L h k m) (Y : Template X)
    {Z : Action β ι L h} (ha : Active X Y Z) : ∃ Z', Special X Y Z' := by
  obtain ⟨g,Q,H⟩ := buffer_sample X Y Z ha
  refine ⟨augment X Z Q, augment_allowed X Y ha H, augment_inside X Y ha H,
    ?_,augment_count X Y ha H,augment_sparse X Y ha H,augment_light X Y ha H,
    augment_steady X Y ha H,augment_pair X Y ha H,augment_spread X Y ha H⟩
  intro i p hp
  exact if_pos (show p ∈ fill X Q i from Or.inl hp)

end Rota.Full
