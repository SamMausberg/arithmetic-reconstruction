import Arithmetic.Rank.Decidability.RankStrictEvaluate

/-!
Sharp consequences conditional on numerical computability.
For a co-r.e. equality test, existential polynomial root conditions
become second-level predicates. Together with unconditional hardness
this proves completeness at that level under exactly the stated
hypothesis. No assertion is made here that the hypothesis holds.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec Postfix
noncomputable section

variable (K : Type*) [Field K]

theorem root_upper {A : Type} [Denumerable A] {P : ℝ → Prop} (r : RootTest A P)
    (l : A → Horner.Code) (hl : Primrec l) (he : ∀ a, r.fn a = Horner.fn (l a))
    (h : Numeric K) : SigmaTwo (Graphs.PropertyAt K P) := by
  let q (z : ℕ × A) := evaluate (Denumerable.ofNat GraphInput z.1) (l z.2)
  have hq : Primrec q :=
    evaluate_prim.comp ((Primrec.ofNat GraphInput).comp fst) (hl.comp snd)
  have hp : PrimrecPred (fun z : ℕ × A => r.ok z.2) := r.valid.comp snd
  have ht := sigma_difference hp.computablePred.to_re
    (re_precompose ((numeric_iff_equality K).mp h) hq.to_comp)
  have hc : Graphs.PropertyAt K P =
      fun n => ∃ a, r.ok a ∧ ¬¬ Equal K (q (n,a)) := by
    funext n
    apply propext
    rw [Graphs.PropertyAt,r.correct]
    apply exists_congr
    intro a
    rw [not_not,he]
    exact and_congr_right fun _ => (evaluate_zero K _ _).symm
  rw [hc]
  exact ht

theorem rationality_complete_of_numeric (h : Numeric K) :
    CompleteTwo (Graphs.PropertyAt K RationalValue) :=
  ⟨root_upper K Horner.rational Horner.linear Horner.linear_prim (fun _ => rfl) h,
    Graphs.rationality_hard K⟩

theorem algebraicity_complete_of_numeric (h : Numeric K) :
    CompleteTwo (Graphs.PropertyAt K (IsAlgebraic ℤ)) :=
  ⟨root_upper K Horner.algebraic id Primrec.id (fun _ => rfl) h,
    Graphs.algebraicity_hard K⟩

theorem three_upper : PiTwo (Graphs.PropertyAt K (fun x => x = 3)) := by
  let f (n : ℕ) := Encodable.encode (Denumerable.ofNat GraphInput n,obstruction)
  have hf : Primrec f :=
    Primrec.encode.comp ((Primrec.ofNat GraphInput).pair (const obstruction))
  have he : Graphs.PropertyAt K (fun x => x = 3) = fun n => PairEqual K (f n) := by
    funext n
    apply propext
    unfold f
    rw [PairEqual,pairCode,Denumerable.ofNat_encode]
    change val K (Denumerable.ofNat GraphInput n) = 3 ↔
      val K (Denumerable.ofNat GraphInput n) = val K obstruction
    rw [obstruction_value]
  rw [he]
  exact (equality_upper K).precompose hf.to_comp

theorem weak_upper : PiTwo (Graphs.PropertyAt K (fun x => x ≤ 3)) := by
  let f (n : ℕ) := Encodable.encode (Denumerable.ofNat GraphInput n,obstruction)
  have hf : Primrec f :=
    Primrec.encode.comp ((Primrec.ofNat GraphInput).pair (const obstruction))
  have he : Graphs.PropertyAt K (fun x => x ≤ 3) = fun n => PairOrder K (f n) := by
    funext n
    apply propext
    unfold f
    rw [PairOrder,pairCode,Denumerable.ofNat_encode]
    change val K (Denumerable.ofNat GraphInput n) ≤ 3 ↔
      val K (Denumerable.ofNat GraphInput n) ≤ val K obstruction
    rw [obstruction_value]
  rw [he]
  exact (order_upper K).precompose hf.to_comp

theorem numeric_iff_above : Numeric K ↔ REPred (AboveThree K) := by
  constructor
  · intro h
    apply (re_precompose (order_of_numeric K h)
      (Computable.id.pair (Computable.const obstruction))).of_eq
    intro s
    change ¬ val K s ≤ val K obstruction ↔ 3 < val K s
    rw [obstruction_value,not_le]
  · intro h
    have hw : REPred (window K) := by
      let l (z : Query) : Input := (join z.1.1 obstruction,z.2,z.1.2+1)
      let u (z : Query) : Input := (join z.1.1 obstruction,z.2+2,z.1.2+1)
      have hs : Primrec (fun z : Query => join z.1.1 obstruction) :=
        join_prim.comp (fst.comp fst) (const obstruction)
      have hk : Primrec (fun z : Query => z.1.2+1) := nat_add.comp (snd.comp fst) (const 1)
      have hl : Primrec l := hs.pair (snd.pair hk)
      have hu : Primrec u := hs.pair ((nat_add.comp snd (const 2)).pair hk)
      apply (re_and (re_precompose h (raw_prim.comp hl).to_comp)
        (re_precompose (below_re K) hu.to_comp)).of_eq
      intro z
      change (3 < fractionalHaemers K (graph (raw (l z)))) ∧ Below K (u z) ↔ _
      rw [raw_above]
      change (((z.2:ℝ) < ((z.1.2+1:ℕ):ℝ)*val K (join z.1.1 obstruction)) ∧
        ((z.1.2+1:ℕ):ℝ)*val K (join z.1.1 obstruction) < ((z.2+2:ℕ):ℝ)) ↔ _
      rw [sum_value,obstruction_value,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      rfl
    exact numeric_of_window K hw

end
end RankUniversal.Graphs.Strict
