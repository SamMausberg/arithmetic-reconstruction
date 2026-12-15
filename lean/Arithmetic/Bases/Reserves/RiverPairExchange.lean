import Arithmetic.Bases.Reserves.RiverPairEndpoint
import Arithmetic.Bases.Reserves.RiverPairRotate
/-!
# Two-row exchanges with a common upper-level deficit bound

The same pair family works for every threshold of the weight function.
The loss uses the worst endpoint of each pair separately at each threshold.
-/
noncomputable section
namespace Rota.Girth.River.Pair
open Set Matroid Pivot
open scoped Classical

variable {α ι : Type*} [Fintype α] [Fintype ι] {M : Matroid α} {c : α → ι}
    {n m : ℕ} {u v x y : α} {i j l : ι} {U S Q : Set α} {w : α → ℝ}


lemma Data.single_order (h : Data M c n) (hm : m + 2 = n) (hij : i ≠ j)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) (w : α → ℝ)
    {σ : Fin m → ι} (hs : Order i j σ) :
    ∃ A B : Set α, Both M c u v j A B ∧
      ∀ t, let U := level w t
           max (loss M A U) (loss M B U) +
            (∑ a : Fin m, if a.val + gap M c U (σ a) < residual M u v U then 1 else 0 : ℕ)
                ≤ residual M u v U + gap M c U i + gap M c U j := by
  obtain ⟨Q,hp⟩ := h.prefix hm hu hv hne w hs m le_rfl
  obtain ⟨p,hj,hp',hla⟩ := h.endpoint hm hij hu hv hne hp.independent hp.card
    hp.color (hp.misses hs) w
  have hi : M.Indep ({v,u} ∪ Q) := by rw [pair_comm]; exact hp.independent
  obtain ⟨q,hj',hq,hlb⟩ := h.endpoint hm hij hv hu hne.symm hi hp.card
    hp.color (hp.misses hs) w
  refine ⟨_,_,⟨hp',hq,Q,p,q,hj,hj',rfl,rfl⟩,?_⟩
  intro t
  have ha := hla t
  have hb := hlb t
  rw [residual_swap M v u] at hb
  have hc := hp.count hs t
  dsimp only at ha hb ⊢
  omega

lemma average [NeZero m] {T di dj d : ℕ} (ht : T ≤ m) (e f : Fin m → ℕ)
    (he : (∑ a, e a) + (di + dj) = d)
    (hf : ∀ z : Fin m, f z + (∑ a : Fin m, if a.val + e (a+z) < T then 1 else 0 : ℕ)
                ≤ T + di + dj) :
    (∑ z, f z) ≤ (m - 1) * (di + dj) + d := by
  let hits := fun z : Fin m ↦ ∑ a : Fin m, if a.val + e (a+z) < T then (1 : ℕ) else 0
  have hh := rotation_count ht e hits (fun _ ↦ le_rfl)
  have hhf : ∑ z, (f z + hits z) ≤ ∑ _z : Fin m, (T + di + dj) :=
    Finset.sum_le_sum fun z _ ↦ hf z
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul,add_assoc T,Nat.mul_add] at hhf
  have hm : 1 ≤ m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : m * (di + dj) = (m - 1) * (di + dj) + (di + dj) := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hm]
  omega

/-- Uniformly choose one of these n−2 pairs to obtain the expected
upper-level bound, simultaneously for all thresholds. -/
theorem pair_exchange (h : Data M c n) (hn : 3 ≤ n) (hij : i ≠ j)
    (hu : c u = i) (hv : c v = i) (hne : u ≠ v) (w : α → ℝ) :
    ∃ A B : Fin (n - 2) → Set α, (∀ z, Both M c u v j (A z) (B z)) ∧
      ∀ t, let U := level w t
           (∑ z, max (loss M (A z) U) (loss M (B z) U))
              ≤ (n - 3) * (gap M c U i + gap M c U j) + (n * rk M U - U.ncard) := by
  let m := n - 2
  have hm : m + 2 = n := by unfold m; omega
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨σ,hs,hg⟩ := h.ordering hm hij
  choose A B hAB hscore using fun z : Fin m ↦ h.single_order hm hij hu hv hne w (hs.rotate z)
  refine ⟨A,B,hAB,?_⟩
  intro t
  let U := level w t
  have he := hg (gap M c U)
  rw [h.total] at he
  exact average (h.residual_max hm u v U) (fun a ↦ gap M c U (σ a))
    (fun z ↦ max (loss M (A z) U) (loss M (B z) U)) he (fun z ↦ hscore z t)

end Rota.Girth.River.Pair
