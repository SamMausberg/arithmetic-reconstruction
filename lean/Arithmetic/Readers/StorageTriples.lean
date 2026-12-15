import Arithmetic.Readers.StorageBank
import Arithmetic.Readers.StoragePacking

/-!
The four triple intersections have independent residuals modulo
the common fourfold intersection. We store that layer first.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma triple_cross (A B D E : Submodule K V) :
    cross A B D E ⊔ cross D E A B = A ⊔ B ⊔ D ⊔ E := by
  unfold cross
  order

def DeepServe (S : Bank K V) (A H : Submodule K V) : Prop :=
  ∀ x, ReadAt S A x → x ∈ A ⊔ H

variable {A B D E U H I J L : Submodule K V} {S : Bank K V}

lemma Detect.deepServe (c : Detect S ⊤ U)
    (i : Detect S U I) (j : Detect S U J) (l : Detect S U L)
    (hu : A ≤ U) (hi : A ≤ I) (hj : A ≤ J) (hl : A ≤ L)
    (target : I ⊓ J ⊓ L ≤ A ⊔ H) : DeepServe S A H := by
  intro x r
  have u := c x Submodule.mem_top (r.weaken hu)
  exact target ⟨⟨i x u (r.weaken hi),j x u (r.weaken hj)⟩,l x u (r.weaken hl)⟩

variable [FiniteDimensional K V]

lemma rd_triples (A B D E : Submodule K V) :
    rd (deep A B D E) =
    rd (A ⊔ B ⊔ D) + rd (A ⊔ B ⊔ E) + rd (A ⊔ D ⊔ E) + rd (B ⊔ D ⊔ E) -
      3 * rd (A ⊔ B ⊔ D ⊔ E) := by
  have p := rd_modular (A ⊔ B ⊔ D) (A ⊔ B ⊔ E)
  have q := rd_modular (D ⊔ E ⊔ A) (D ⊔ E ⊔ B)
  have r := rd_modular (cross A B D E) (cross D E A B)
  rw [triple_cross] at r
  rw [show A ⊔ B ⊔ D ⊔ (A ⊔ B ⊔ E) = A ⊔ B ⊔ D ⊔ E by order] at p
  rw [show D ⊔ E ⊔ A ⊔ (D ⊔ E ⊔ B) = A ⊔ B ⊔ D ⊔ E by order] at q
  unfold deep cross
  unfold cross at r
  rw [show A ⊔ D ⊔ E = D ⊔ E ⊔ A by order,show B ⊔ D ⊔ E = D ⊔ E ⊔ B by order]
  linarith only [p,q,r]

theorem store_triples (h : H = deep A B D E) :
    CanStore (dimV K V - rd H) (fun S => DeepServe S A H ∧ DeepServe S B H ∧
      DeepServe S D H ∧ DeepServe S E H) := by
  let W := A ⊔ B ⊔ D ⊔ E
  have u := CanStore.step (show W ≤ ⊤ by exact le_top)
  have i := CanStore.step (show A ⊔ B ⊔ D ≤ W by unfold W; order)
  have j := CanStore.step (show A ⊔ B ⊔ E ≤ W by unfold W; order)
  have l := CanStore.step (show A ⊔ D ⊔ E ≤ W by unfold W; order)
  have m := CanStore.step (show B ⊔ D ⊔ E ≤ W by unfold W; order)
  apply ((((u.add i).add j).add l).add m).rearrange
  · rw [rd_top, h,rd_triples]
    unfold W
    linarith
  · rintro S ⟨⟨⟨⟨c,p⟩,q⟩,r⟩,t⟩
    refine ⟨c.deepServe p q r (by unfold W; order) (by order) (by order) (by order) ?_,
      c.deepServe p q t (by unfold W; order) (by order) (by order) (by order) ?_,
      c.deepServe p r t (by unfold W; order) (by order) (by order) (by order) ?_,
      c.deepServe q r t (by unfold W; order) (by order) (by order) (by order) ?_⟩
    · rw [h, near_join_deep]
      unfold near cross
      order
    · rw [h,deep12,near_join_deep]
      unfold near cross
      order
    · rw [h,deep23,deep12,near_join_deep]
      unfold near cross
      order
    · rw [h,deep34,deep23,deep12,near_join_deep]
      unfold near cross
      order

end ExactStorage
end
