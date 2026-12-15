import Arithmetic.Bases.RepeatedPoints.RotaFullScale
import Arithmetic.Bases.RepeatedPoints.RotaFullPerm

/-! A deterministic schedule of buffer groups and active rows.
A single permutation of all the rows preserves these properties. -/

noncomputable section
open scoped Classical
open Set Equiv Rota.Girth
namespace Rota.Full.RowSelection

variable {ι : Type*} [Fintype ι] {n d L h k m : ℕ}

structure Schedule (n L h k m : ℕ) (size : Block L h → ℕ) (buffer : ι → Block L h)
    (active : Fin L → Set ι) : Prop where
  width : ∀ s, n / k ≤ size s ∧ size s ≤ n / k + 1
  card : ∀ s, {i | buffer i = s}.ncard = size s
  total : ∑ s, size s = n
  count : ∀ r, (active r).ncard = m
  disjoint : ∀ r t, r ≠ t → Disjoint (active r) (active t)
  distinct : ∀ r, ∀ i ∈ active r, (buffer i).1.1 ≠ r

lemma sizes (P : Params n d L h k m) :
    ∃ size : Block L h → ℕ,
      (∀ s, n / k ≤ size s ∧ size s ≤ n / k + 1) ∧ ∑ s, size s = n := by
  have hm : n % k ≤ (Finset.univ : Finset (Block L h)).card := by
    rw [Finset.card_univ, P.card_block]
    exact (Nat.mod_lt n P.kpos).le
  obtain ⟨T, -, ht⟩ := Finset.exists_subset_card_eq hm
  refine ⟨fun s ↦ n / k + if s ∈ T then 1 else 0, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ T <;> simp [hs]
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, P.card_block,
      Nat.nsmul_eq_mul, Finset.sum_ite_mem Finset.univ T (fun _ ↦ (1:ℕ)), Finset.univ_inter,
      Finset.sum_const, Nat.nsmul_eq_mul, mul_one, ht, add_comm]
    exact Nat.mod_add_div n k

lemma fibers (size : Block L h → ℕ) (ht : ∑ s, size s = n) (hc : Fintype.card ι = n) :
    ∃ buffer : ι → Block L h, ∀ s, {i | buffer i = s}.ncard = size s := by
  let e : ((s : Block L h) × Fin (size s)) ≃ ι :=
    Fintype.equivOfCardEq (by rw [Fintype.card_sigma, hc]; simpa using ht)
  let buffer : ι → Block L h := fun i ↦ (e.symm i).1
  refine ⟨buffer, fun s ↦ ?_⟩
  have hu : (univ : Set (Fin (size s))).ncard = size s := by
    simp [Nat.card_eq_fintype_card]
  refine (Set.ncard_congr (s := univ) (t := {i | buffer i = s})
    (fun j : Fin (size s) ↦ fun _ ↦ e ⟨s,j⟩) ?_ ?_ ?_).symm.trans hu
  · simp [buffer]
  · exact fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj (e.injective h)).2
  · intro i hi
    obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective i
    simp only [mem_setOf_eq, buffer, Equiv.symm_apply_apply] at hi
    subst t
    exact ⟨j, mem_univ _, rfl⟩

lemma successors (P : Params n d L h k m) :
    ∃ c : Fin L → Block L h, Function.Injective c ∧ ∀ r, (c r).1.1 ≠ r := by
  let u : Fin L → Fin L := fun r ↦
    if a : r.val + 1 < L then ⟨r.val+1,a⟩ else ⟨0,P.Lpos⟩
  have hu : Function.Injective u := by
    intro r t he
    apply Fin.ext
    have he' := congrArg Fin.val he
    unfold u at he'
    split at he' <;> split at he' <;> simp only at he' <;> omega
  refine ⟨fun r ↦ ((u r,false), ⟨0,P.hpos⟩), ?_, ?_⟩
  · exact fun _ _ he ↦ hu (congrArg (fun s : Block L h ↦ s.1.1) he)
  · intro r he
    have hL := P.Llo
    have he' : (u r).val = r.val := congrArg Fin.val he
    unfold u at he'
    split at he' <;> simp only at he' <;> omega

lemma schedule (P : Params n d L h k m) (hc : Fintype.card ι = n) :
    ∃ size, ∃ buffer : ι → Block L h, ∃ active, Schedule n L h k m size buffer active := by
  obtain ⟨size,hw,ht⟩ := sizes P
  obtain ⟨buffer,hb⟩ := fibers size ht hc
  obtain ⟨c,hc,hd⟩ := successors P
  have hsub (r : Fin L) : m ≤ {i | buffer i = c r}.ncard := by
    rw [hb, ← P.active]
    exact (Nat.div_le_div_left (Nat.le_self_pow (by decide : 5 ≠ 0) _) P.kpos).trans
      (hw _).1
  choose active ha hn using fun r ↦ Set.exists_subset_card_eq (hsub r)
  refine ⟨size,buffer,active,hw,hb,ht,hn,?_,?_⟩
  · intro r t hrt
    rw [Set.disjoint_left]
    intro i hir hit
    have h₁ : buffer i = c r := ha r hir
    have h₂ : buffer i = c t := ha t hit
    exact hrt (hc (h₁.symm.trans h₂))
  · intro r i hi
    have h₁ : buffer i = c r := ha r hi
    rw [h₁]
    exact hd r

omit [Fintype ι] in
lemma Schedule.perm {size : Block L h → ℕ} {buffer : ι → Block L h}
    {active : Fin L → Set ι} (H : Schedule n L h k m size buffer active) (σ : Perm ι) :
    Schedule n L h k m size (fun i ↦ buffer (σ i)) (fun r ↦ {i | σ i ∈ active r}) := by
  refine ⟨H.width, fun s ↦ ?_, H.total, fun r ↦ ?_, ?_, ?_⟩
  · exact (card_set_perm {i | buffer i = s} σ).trans (H.card s)
  · exact (card_set_perm (active r) σ).trans (H.count r)
  · intro r t hrt
    exact Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Set.disjoint_left.mp (H.disjoint r t hrt) h₁ h₂
  · exact fun r i hi ↦ H.distinct r (σ i) hi

end Rota.Full.RowSelection
