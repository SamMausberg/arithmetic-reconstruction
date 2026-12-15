import Arithmetic.Bases.RepeatedPoints.RotaFullFrameChain

/-! Single-path switches in a proper rectangular arrangement. -/

noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι : Type*} {X Y : ι → γ} {p q : γ} {S : Set ι}

lemma mix_injective (hx : Injective X) (hy : Injective Y)
    (h : ∀ i j, Y i = X j → (i ∈ S ↔ j ∈ S)) : Injective (mix S X Y) := by
  intro i j he
  unfold mix at he
  split_ifs at he with hi hj hk
  · exact hy he
  · exact (hj ((h _ _ he).mp hi)).elim
  · exact (hi ((h _ _ he.symm).mp hk)).elim
  · exact hx he

lemma mix_range [Finite γ] (hx : Injective X) (hy : Injective Y)
    (h : ∀ i j, Y i = X j → (i ∈ S ↔ j ∈ S))
    (hp : p ∈ range X \ range Y) (hq : q ∈ range Y \ range X)
    (hp' : X '' S \ Y '' S = {p}) (hq' : Y '' S \ X '' S = {q}) :
    range (mix S X Y) = insert q (range X \ {p}) := by
  refine eq_of_subset_of_ncard_le ?_ ?_
  · rintro _ ⟨i,rfl⟩
    unfold mix
    split
    next hi =>
      by_cases hm : Y i ∈ X '' S
      · exact Or.inr ⟨image_subset_range _ _ hm,fun he ↦ hp.2 ⟨i,he⟩⟩
      exact Or.inl (hq'.subset ⟨⟨i,hi,rfl⟩,hm⟩)
    next hi =>
      refine Or.inr ⟨mem_range_self i,fun he ↦ ?_⟩
      obtain ⟨j,hj,hj'⟩ := (singleton_subset_iff.mp hp'.symm.subset).1
      exact hi ((hx (hj'.trans (show X i = p from he).symm)) ▸ hj)
  rw [ncard_insert_of_notMem (show q ∉ range X \ {p} from fun hh ↦ hq.2 hh.1),
    ncard_diff_singleton_add_one hp.1,ncard_range_of_injective hx,
    ncard_range_of_injective (mix_injective hx hy h)]

variable {b : ℕ}

def col (Z : ι → Fin b → γ) (c : Fin b) : ι → γ := fun i ↦ Z i c

structure Proper (T : ι → Set γ) (Z : ι → Fin b → γ) : Prop where
  rows : Arranged T Z
  cols : ∀ c, Injective (col Z c)

def switch (Z : ι → Fin b → γ) (c d : Fin b) (S : Set ι) : ι → Fin b → γ :=
  fun i j ↦ if i ∈ S then Z i (Equiv.swap c d j) else Z i j

variable {Z : ι → Fin b → γ} {T : ι → Set γ} {c d : Fin b}

lemma switch_left (Z : ι → Fin b → γ) (c d : Fin b) (S : Set ι) :
    col (switch Z c d S) c = mix S (col Z c) (col Z d) := by
  funext i
  simp [col,switch,mix]

lemma switch_right (Z : ι → Fin b → γ) (c d : Fin b) (S : Set ι) :
    col (switch Z c d S) d = mix S (col Z d) (col Z c) := by
  funext i
  simp [col,switch,mix]

lemma switch_rest {e : Fin b} (h₁ : e ≠ c) (h₂ : e ≠ d) :
    col (switch Z c d S) e = col Z e := by
  funext i
  simp [col,switch,Equiv.swap_apply_of_ne_of_ne h₁ h₂]

lemma path_cross (hy : Injective Y) (hp : p ∉ range Y) :
    ∀ i j, Y i = X j → (i ∈ path X Y p ↔ j ∈ path X Y p) :=
  fun _ _ e ↦ ⟨fun hi ↦ Chain.next hi e,path_prev hy hp e⟩

lemma Proper.switched (h : Proper T Z) (hp : p ∈ range (col Z c) \ range (col Z d)) :
    Proper T (switch Z c d (path (col Z c) (col Z d) p)) := by
  constructor
  · intro i
    by_cases hi : i ∈ path (col Z c) (col Z d) p
    · have he : switch Z c d (path (col Z c) (col Z d) p) i = Z i ∘ Equiv.swap c d := by
        funext; simp [switch,hi]
      rw [he]
      exact ⟨(h.rows i).1.comp (Equiv.swap c d).injective,
        (Equiv.swap c d).surjective.range_comp _ |>.trans (h.rows i).2⟩
    have he : switch Z c d (path (col Z c) (col Z d) p) i = Z i := by funext; simp [switch,hi]
    rw [he]
    exact h.rows i
  intro e
  by_cases hc : e = c
  · rw [hc,switch_left]
    exact mix_injective (h.cols _) (h.cols _) (path_cross (h.cols _) hp.2)
  by_cases hd : e = d
  · rw [hd,switch_right]
    exact mix_injective (h.cols _) (h.cols _)
      (fun i j he ↦ (path_cross (h.cols _) hp.2 j i he.symm).symm)
  rw [switch_rest hc hd]
  exact h.cols e

theorem Proper.exchange [Finite γ] (h : Proper T Z) (c d : Fin b) :
    ∃ g : γ → γ, BijOn g (range (col Z c) \ range (col Z d))
        (range (col Z d) \ range (col Z c)) ∧
      ∀ p ∈ range (col Z c) \ range (col Z d), ∃ S : Set ι,
        Proper T (switch Z c d S) ∧
        range (col (switch Z c d S) c) = insert (g p) (range (col Z c) \ {p}) ∧
        range (col (switch Z c d S) d) = insert p (range (col Z d) \ {g p}) := by
  obtain ⟨g,hg,ht⟩ := match_paths (h.cols c) (h.cols d)
  refine ⟨g,hg,fun p hp ↦ ⟨_,h.switched hp,?_,?_⟩⟩
  · rw [switch_left]
    exact mix_range (h.cols c) (h.cols d) (path_cross (h.cols d) hp.2) hp
      (hg.mapsTo hp) (path_head hp) (ht p hp)
  rw [switch_right]
  exact mix_range (h.cols d) (h.cols c)
    (fun i j he ↦ (path_cross (h.cols d) hp.2 j i he.symm).symm)
    (hg.mapsTo hp) hp (ht p hp) (path_head hp)

end Rota.Full.Balance
