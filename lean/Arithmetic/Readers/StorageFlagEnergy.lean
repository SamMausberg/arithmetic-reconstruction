import Arithmetic.Readers.StorageCount
import Arithmetic.Readers.StorageNoTriple

/-!
Per-column entropy bound for two nested families of events. The
coarser bound first limits total visitation to two. The sharper bound
then handles the two conditional entropies simultaneously.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V I A : Type*} [Field K] [AddCommGroup V] [Module K V]

structure Aligned (L : I → Submodule K V) (M : V → A) (P : I → V → Prop) : Prop where
  fixed : ∀ i, Fixed (L i) (P i)
  letters : ∀ i x y, x-y ∈ L i → P i x → M x = M y

structure CompatibleEdges (P : I → V → Prop) (E : I → I → Prop) : Prop where
  distinct : ∀ i j, E i j → i ≠ j
  symmetric : ∀ i j, E i j → E j i
  together : ∀ i j, i ≠ j → ∀ x, P i x → P j x → E i j

variable [Fintype V] [Fintype I] [Fintype A] [Nontrivial A]
variable {L : I → Submodule K V} {M : V → A} {P Q : I → V → Prop} {E : I → I → Prop}

lemma Aligned.energy (a : Aligned L M P) (nt : NoTriple L) (e : CompatibleEdges P E)
    (G H : I → Submodule K V) (inc : ∀ i j, E i j → H i ≤ L i ⊔ L j) :
    2 * width A * mean (fun x => countVisits P x ^ 2) ≤
      2 * width A * (∑ i, visits (P i)) +
      3 * width A * (∑ i, visits (P i)) * (∑ i, loss (G i) M (P i)) +
      2 * ∑ i, powerOn (H i) (signal M (P i)) := by
  have b : SignalBounds L (fun i => signal M (P i)) E (width A)
      (fun i => visits (P i)) (fun i => loss (G i) M (P i)) := by
    refine ⟨width_pos.le,fun _ => visits_nonneg _,fun _ => loss_nonneg _ _ _,
      fun i => signal_fixed (a.fixed i) (a.letters i),fun i => signal_diag _ _,?_,
      e.symmetric,fun i => mean_debt_bound _ _ _⟩
    intro i j ne off
    exact signal_separated M (fun x p q => off (e.together i j ne x p q))
  have indp (i j k : I) (p : E i j) (q : E i k) (ne : j ≠ k) :
      L i ⊔ L j ⊔ (L i ⊔ L k) = ⊤ := by
    rw [show L i ⊔ L j ⊔ (L i ⊔ L k) = L i ⊔ L j ⊔ L k by order]
    exact nt i j k (e.distinct i j p) (e.distinct i k q) ne
  have h := b.global H inc indp
  rw [signal_total,←mul_assoc] at h
  exact h

theorem Aligned.total_visits (a : Aligned L M P) (nt : NoTriple L)
    (uniform : ∀ i, loss (⊤ : Submodule K V) M (P i) = 0) :
    (∑ i, visits (P i)) ≤ 2 := by
  have e : CompatibleEdges P (fun i j => i ≠ j) :=
    ⟨fun _ _ => id,fun _ _ => Ne.symm,fun _ _ ne _ _ _ => ne⟩
  have h := a.energy nt e (fun _ => ⊤) (fun _ => ⊥) (fun _ _ _ => bot_le)
  simp only [uniform,Finset.sum_const_zero,mul_zero,add_zero] at h
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    weak_power (⊥ : Submodule K V) M (P i)
  rw [← Finset.mul_sum] at b
  have c := mean_sq_lower (countVisits P)
  rw [mean_visits] at c
  exact visit_numeric width_pos c (by linarith only [h,b])

theorem Aligned.two_rates (a : Aligned L M P) (nt : NoTriple L)
    (e : CompatibleEdges P E) (G H : I → Submodule K V)
    (inc : ∀ i j, E i j → H i ≤ L i ⊔ L j)
    (sl : ∀ i, Sliced (H i) (P i) (Q i))
    (alone : ∀ i j, i ≠ j → ∀ x, Q i x → ¬P j x)
    (two : (∑ i, visits (P i)) ≤ 2) :
    (∑ i, symbolRate (G i) M (P i)) + (∑ i, symbolRate (H i) M (Q i)) +
      (∑ i, loss (H i) M (Q i))/2 ≤ 2 := by
  have m := count_mean (fun i => (sl i).sub) alone
  have h := a.energy nt e G H inc
  have b := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (sl i).sharp M
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←Finset.mul_sum,
    Finset.sum_sub_distrib] at b
  have du := Finset.sum_nonneg (s:=Finset.univ) fun i _ => loss_nonneg (G i) M (P i)
  have p := visit_sharp (width_pos (A:=A)) two m du
    (v:=∑ i, loss (H i) M (Q i)) (by linarith only [b,h])
  simp only [loss,Finset.sum_sub_distrib] at p ⊢
  linarith only [p]

end ExactStorage
end
