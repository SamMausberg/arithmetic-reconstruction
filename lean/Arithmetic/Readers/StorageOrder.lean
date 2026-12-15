import Arithmetic.Readers.StorageCharge

/-!
The order bound. At a fixed input an address is allocated to the first
reader claiming it. Every later reader who could also claim it has no
remaining entropy in that address after conditioning on earlier pairs.
-/
noncomputable section
open Real Module
open scoped Classical
namespace ExactStorage

variable {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {A B D E G : Submodule K V} {s : V → C → K} {T U R S : V → C → Option K}

def orderPrice (A B D E : Submodule K V) :=
  dimV K V - rd A + (rd (B ⊔ A) - rd B) +
    (rd ((D ⊔ A) ⊓ (D ⊔ B)) - rd D) + (rd (pool E A B D) - rd E)

def onlyFirst (T : V → C → Option K) (c : C) (prior : V → Prop) (x : V) :=
  if prior x then (0 : ℝ) else seen T c x

variable [Fintype V] [Fintype K]

lemma hcond_fixed (G : Submodule K V) (w : K → V → ℝ) :
    Fixed G (hcond G w) := by
  intro x y h
  unfold hcond
  congr 1
  exact funext (fun a => av_fixed G (w a) x y h)

lemma Private.ent_zero (P : Private A s T) (Q : Private B s U)
    (h : G ≤ A ⊔ B) {x : V} {c : C} (hx : U x c ≠ none) :
    hcond G (hit T c) x = 0 := by
  cases p : U x c with
  | none => exact (hx p).elim
  | some a => exact P.forced Q h (claims_here _ p)

lemma entropy_first (G : Submodule K V) (T : V → C → Option K) (c : C)
    (prior : V → Prop) (h : ∀ x, prior x → hcond G (hit T c) x = 0) :
    mean (hcond G (hit T c)) ≤ mean (onlyFirst T c prior) * log (Fintype.card K) := by
  have aux (x : V) :
      hcond G (hit T c) x ≤ av G (onlyFirst T c prior) x * log (Fintype.card K) := by
    by_cases p : hcond G (hit T c) x = 0
    · rw [p]
      refine mul_nonneg (av_nonneg ?_ _ _) (alphabet_log_pos K).le
      intro y
      unfold onlyFirst
      split
      · exact le_rfl
      · exact seen_nonneg _ _ _
    · have e : av G (onlyFirst T c prior) x = av G (seen T c) x := by
        apply av_congr
        intro y hy
        have h0 : ¬prior y := fun q =>
          p ((hcond_fixed G (hit T c) y x hy).symm.trans (h y q))
        exact if_neg h0
      rw [e]
      exact hcond_le _ _ _ _
  have p := mean_mono aux
  rw [mean_mul',mean_av] at p
  exact p

theorem Private.order_cell (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) (c : C) :
    mean (seen T c) * log (Fintype.card K) +
      mean (hcond (B ⊔ A) (hit U c)) +
      mean (hcond ((D ⊔ A) ⊓ (D ⊔ B)) (hit R c)) +
      mean (hcond (pool E A B D) (hit S c)) ≤ log (Fintype.card K) := by
  let t := fun x => T x c ≠ none
  let u := fun x => T x c ≠ none ∨ U x c ≠ none
  let r := fun x => T x c ≠ none ∨ U x c ≠ none ∨ R x c ≠ none
  have b := entropy_first (B ⊔ A) U c t (fun _ h => Q.ent_zero P le_rfl h)
  have d := entropy_first ((D ⊔ A) ⊓ (D ⊔ B)) R c u (fun _ h =>
    h.elim (fun z => J.ent_zero P inf_le_left z) (fun z => J.ent_zero Q inf_le_right z))
  have e := entropy_first (pool E A B D) S c r (fun _ h =>
    h.elim (fun z => W.ent_zero P (inf_le_left.trans inf_le_left) z)
      (fun k => k.elim (fun z => W.ent_zero Q (inf_le_left.trans inf_le_right) z)
        (fun z => W.ent_zero J inf_le_right z)))
  have alg (x : V) :
      seen T c x + onlyFirst U c t x + onlyFirst R c u x + onlyFirst S c r x ≤ 1 := by
    unfold onlyFirst seen t u r
    by_cases i : T x c = none
    · by_cases j : U x c = none
      · by_cases k : R x c = none
        · by_cases l : S x c = none <;> norm_num [i,j,k,l]
        · norm_num [i,j,k]
      · norm_num [i,j]
    · norm_num [i]
  have f := mean_mono alg
  simp only [mean_add, mean_const] at f
  have g := mul_le_mul_of_nonneg_right f (alphabet_log_pos K).le
  linarith only [b,d,e,g]

variable [Fintype C]

/-- The same argument applies in any prescribed reader order. -/
theorem Private.order_bound (P : Private A s T) (Q : Private B s U)
    (J : Private D s R) (W : Private E s S) :
    orderPrice A B D E ≤ Fintype.card C := by
  have a := separations_seen P.separates
  have b := certificate_entropy Q.separates (B ⊔ A)
  have d := certificate_entropy J.separates ((D ⊔ A) ⊓ (D ⊔ B))
  have e := certificate_entropy W.separates (pool E A B D)
  have p := Finset.sum_le_sum (s := Finset.univ) (fun c _ => P.order_cell Q J W c)
  simp only [Finset.sum_add_distrib, Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at p
  apply le_of_mul_le_mul_right _ (alphabet_log_pos K)
  unfold orderPrice rd dimV
  linarith only [a,b,d,e,p]

end ExactStorage
end
