import Arithmetic.Bases.RepeatedPoints.RotaFullDef

/-!
# Alternating paths between two columns

For two injective columns we pair the unmatched points. Each pair can be
exchanged by interchanging just the two entries on a subset of the rows.
The construction uses a least reachability relation and finiteness.
-/
noncomputable section
open Set Function
open scoped Classical
namespace Rota.Full.Balance

variable {γ ι : Type*}

lemma diff_add_inter [Finite γ] (X Y : Set γ) :
    (X \ Y).ncard + (X ∩ Y).ncard = X.ncard := by
  have he : X \ (X ∩ Y) = X \ Y := by ext; simp
  rw [← he]
  exact ncard_diff_add_ncard_of_subset inter_subset_left

lemma diff_same [Finite γ] {X Y : Set γ} (h : X.ncard = Y.ncard) :
    (X \ Y).ncard = (Y \ X).ncard := by
  have h₁ := diff_add_inter X Y
  have h₂ := diff_add_inter Y X
  rw [inter_comm Y X] at h₂
  omega

def mix (S : Set ι) (X Y : ι → γ) (i : ι) : γ := if i ∈ S then Y i else X i

inductive Chain (X Y : ι → γ) (p : γ) : ι → Prop
  | start (i) : X i = p → Chain X Y p i
  | next {i j} : Chain X Y p i → Y i = X j → Chain X Y p j

def path (X Y : ι → γ) (p : γ) : Set ι := {i | Chain X Y p i}

variable {X Y : ι → γ} {p q : γ} {i j : ι}

lemma path_prev (hy : Injective Y) (hp : p ∉ range Y)
    (he : Y i = X j) (hj : j ∈ path X Y p) : i ∈ path X Y p := by
  change Chain X Y p j at hj
  cases hj with
  | start j hj => exact (hp ⟨i,he.trans hj⟩).elim
  | @next k j hk hk' =>
    have hi : i = k := hy (he.trans hk'.symm)
    exact hi.symm ▸ hk

lemma path_unique (hy : Injective Y) (hp : p ∉ range Y) (hq : q ∉ range Y)
    (hi : i ∈ path X Y p) (hi' : i ∈ path X Y q) : p = q := by
  change Chain X Y p i at hi
  induction hi with
  | start i he =>
    change Chain X Y q i at hi'
    cases hi' with
    | start _ h => exact he.symm.trans h
    | @next j _ _ h => exact (hp ⟨j,h.trans he⟩).elim
  | next _ he ih => exact ih (path_prev hy hq he hi')

lemma path_head (hp : p ∈ range X \ range Y) :
    X '' (path X Y p) \ Y '' (path X Y p) = {p} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨i,hi,rfl⟩,hx⟩
    change Chain X Y p i at hi
    cases hi with
    | start _ h => exact h
    | @next j _ hj h => exact (hx ⟨j,hj,h⟩).elim
  · obtain ⟨i,hi⟩ := hp.1
    exact singleton_subset_iff.mpr ⟨⟨i,Chain.start i hi,hi⟩,fun h ↦ hp.2 (image_subset_range _ _ h)⟩

lemma path_tail [Finite γ] (hx : Injective X) (hy : Injective Y)
    (hp : p ∈ range X \ range Y) :
    ∃ q ∈ range Y \ range X, Y '' (path X Y p) \ X '' (path X Y p) = {q} := by
  have hc : (X '' path X Y p).ncard = (Y '' path X Y p).ncard := by
    rw [ncard_image_of_injOn hx.injOn,ncard_image_of_injOn hy.injOn]
  have he := (diff_same hc).symm
  rw [path_head hp,ncard_singleton] at he
  obtain ⟨q,hq⟩ := ncard_eq_one.mp he
  have hq' := singleton_subset_iff.mp hq.symm.subset
  obtain ⟨i,hi,rfl⟩ := hq'.1
  exact ⟨Y i,⟨mem_range_self _,fun ⟨j,hj⟩ ↦
    hq'.2 ⟨j,Chain.next hi hj.symm,hj⟩⟩,hq⟩

lemma match_paths [Finite γ] (hx : Injective X) (hy : Injective Y) :
    ∃ g : γ → γ, BijOn g (range X \ range Y) (range Y \ range X) ∧
      ∀ p ∈ range X \ range Y, Y '' path X Y p \ X '' path X Y p = {g p} := by
  have h (p : γ) : ∃ q, p ∈ range X \ range Y →
      q ∈ range Y \ range X ∧ Y '' path X Y p \ X '' path X Y p = {q} := by
    by_cases hp : p ∈ range X \ range Y
    · obtain ⟨q,hq,he⟩ := path_tail hx hy hp
      exact ⟨q,fun _ ↦ ⟨hq,he⟩⟩
    exact ⟨p,fun hh ↦ (hp hh).elim⟩
  choose g hg using h
  have hi : InjOn g (range X \ range Y) := by
    intro p hp q hq he
    have h₁ := singleton_subset_iff.mp (hg p hp).2.symm.subset
    have h₂ := singleton_subset_iff.mp (hg q hq).2.symm.subset
    obtain ⟨i,hi,hi'⟩ := h₁.1
    obtain ⟨j,hj,hj'⟩ := h₂.1
    have hij : i = j := hy (hi'.trans (he.trans hj'.symm))
    exact path_unique hy hp.2 hq.2 hi (hij.symm ▸ hj)
  have he : g '' (range X \ range Y) = range Y \ range X := by
    apply eq_of_subset_of_ncard_le (image_subset_iff.mpr (fun p hp ↦ (hg p hp).1))
    rw [ncard_image_of_injOn hi,diff_same (show (range X).ncard = (range Y).ncard by
      rw [ncard_range_of_injective hx,ncard_range_of_injective hy])]
    exact le_rfl
  exact ⟨g,he ▸ hi.bijOn_image,fun p hp ↦ (hg p hp).2⟩

end Rota.Full.Balance
