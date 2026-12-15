import Arithmetic.Bases.RepeatedPoints.RotaFullPassWeights
import Arithmetic.Bases.RepeatedPoints.RotaFullAssign

/-! Independently round the corrected assignment in each row, using a null
block for labels which do not require an assignment. -/
noncomputable section
open scoped Classical
namespace Rota.Full.Pass
open Set Girth

variable {β ι : Type*} [Fintype β] [Fintype ι]
  {M : Matroid β} {B : ι → Set β} {n d L h k m : ℕ}
  {X : Config M B n d L h k m} {Y : Template X} {Z : Action β ι L h}


structure Assigned (X : Config M B n d L h k m) (Y : Template X) (Z : Action β ι L h)
    (g : Draw β ι L h) (i : ι) (a : β → Option (Block L h)) : Prop where
  allowed : ∀ p s, a p = some s → cell X Y Z g i p s
  full : ∀ p ∈ free B Z g i, a p ≠ none
  quota : ∀ s, {p | a p = some s}.ncard = cap X g i s

structure Settled (X : Config M B n d L h k m) (Y : Template X) (Z : Action β ι L h)
    (g : Draw β ι L h) (a : Action β ι L h) : Prop where
  row : ∀ i, Assigned X Y Z g i (a i)
  filled : ∀ i, ∀ s ∈ X.passive i,
    (claim g i s).ncard + cap X g i s = X.size s
  room : ∀ i, ∀ s ∈ X.passive i, X.size s ≤ L^20 * cap X g i s
  light : ∀ p s, 10^7 * {i | a i p = some s}.ncard ≤ X.size s

variable {D : Delivery X Y Z} {g : Draw β ι L h}

lemma Corrected.law {i : ι} {w : β → Block L h → ℝ}
    (C : Corrected X Y Z g i w) :
    ∃ ν : Law (β → Option (Block L h)),
      (∀ a, 0 < ν.mass a → Assigned X Y Z g i a) ∧
      ∀ p s, ν.prob (fun a ↦ a p = some s) = w p s := by
  let u : β → Option (Block L h) → ℝ := fun p o ↦
    o.elim (bit (p ∉ free B Z g i)) (w p)
  let c : Option (Block L h) → ℕ := fun o ↦
    o.elim ((free B Z g i)ᶜ.ncard) (cap X g i)
  have hn (p : β) (j : Option (Block L h)) : 0 ≤ u p j := by
    cases j with
    | none => exact bit_nonneg _
    | some s => exact C.nonneg p s
  have hr (p : β) : ∑ j, u p j = 1 := by
    rw [Fintype.sum_option]
    change bit (p ∉ free B Z g i) + ∑ s, w p s = 1
    rw [C.row]
    by_cases hp : p ∈ free B Z g i <;> simp [hp]
  have hc (j : Option (Block L h)) : ∑ p, u p j = (c j:ℝ) := by
    cases j with
    | none => exact bit_total (fun p ↦ p ∉ free B Z g i)
    | some s => exact C.exact_cap s
  obtain ⟨ν,hν,hp⟩ := assign u c hn hr hc
  refine ⟨ν,?_,fun p s ↦ hp p (some s)⟩
  intro a ha
  obtain ⟨hu,hc⟩ := hν a ha
  refine ⟨?_,?_,fun s ↦ hc (some s)⟩
  · intro p s he
    have h := hu p
    rw [he] at h
    exact C.allowed h
  intro p he hm
  have h := hu p
  rw [hm] at h
  change 0 < bit (p ∉ free B Z g i) at h
  simp [he] at h

lemma First.sparse (F : First D g)
    (w : ι → β → Block L h → ℝ)
    (C : ∀ i, Corrected X Y Z g i (w i))
    (ν : ι → Law (β → Option (Block L h)))
    (means : ∀ i p s, (ν i).prob (fun a ↦ a p = some s) = w i p s) :
    ∃ a : Action β ι L h, (∀ i, 0 < (ν i).mass (a i)) ∧
      ∀ p s, 10^7 * {i | a i p = some s}.ncard ≤ X.size s := by
  have hb : Fintype.card (Block L h) ≤ n^1 := by rw [pow_one]; exact X.par.card_block_le
  have hc := Often.count X.par ν (fun _ : β × Block L h ↦ univ)
    (fun e _ a ↦ a e.1 = some e.2)
    ((card_prod_small X.input.cols hb).trans
      (Nat.pow_le_pow_right X.par.npos (by decide)))
    (fun _ ↦ by simp [Nat.card_eq_fintype_card,X.input.rows])
  obtain ⟨a,ha,ht⟩ := hc.pick (by have := X.par.nbig; omega)
  refine ⟨a,indep_mass_pos ν a ha,?_⟩
  intro p s
  have he := (abs_le.mp (ht (p,s))).2
  simp only [mem_univ,true_and,toFinset_univ,means] at he
  apply Bounds.light X.par (X.groups.width s).1 (F.occurrences p)
  have hh : ∑ i, w i p s ≤ ({i | p ∈ free B Z g i}.ncard:ℝ) * (200*L/k) := by
    rw [← bit_total,Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ (C i).upper p s
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add_right hh _)

theorem settle (H : Special X Y Z) (F : First D g) :
    ∃ a, Settled X Y Z g a := by
  choose w hw using F.correct_row H
  choose ν hν means using fun i ↦ (hw i).law
  obtain ⟨a,ha,hs⟩ := F.sparse w hw ν means
  exact ⟨a, fun i ↦ hν i _ (ha i),fun i _ hs ↦ (hw i).fill hs,
    fun i _ hs ↦ (hw i).room F hs,hs⟩

end Rota.Full.Pass
