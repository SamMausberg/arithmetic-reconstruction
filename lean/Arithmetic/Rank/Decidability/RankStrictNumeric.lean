import Arithmetic.Rank.Decidability.RankStrictChoice
import Arithmetic.Rank.Decidability.RankStrictDivergence

/-!
Uniform approximation of fractional Haemers values is equivalent to
semideciding failure of equality with the single constant three. The
same condition is equivalent to semidecidability of failed comparisons
and failed equalities. This is an equivalence, without a claim of
decidability of the common condition.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec
noncomputable section

variable (K : Type*) [Field K]

def Numeric :=
  ∃ f : GraphInput → ℕ → ℕ, Computable₂ f ∧ ∀ s (k : ℕ),
    (k+1:ℝ)*val K s < f s k ∧ (f s k:ℝ) < (k+1:ℝ)*val K s+2

theorem obstruction_value : val K obstruction = 3 :=
  RankGap.Ternary.rate_three (graph obstruction) K
    (fun _ hn _ hr => (Nat.le_succ _).trans ((obstruction_profile K hn).2 hr))
    (fun _ hn => ⟨_,(obstruction_profile K hn).1,le_rfl⟩)

abbrev Query := (GraphInput × ℕ) × ℕ

def window (z : Query) :=
  (z.2:ℝ) < (z.1.2+1:ℝ)*(val K z.1.1+3) ∧
    (z.1.2+1:ℝ)*(val K z.1.1+3) < z.2+2

theorem window_re (h : REPred (fun s => ¬IsThree K s)) : REPred (window K) := by
  let l (z : Query) : Input := (join z.1.1 obstruction,z.2,z.1.2+1)
  let u (z : Query) : Input := (join z.1.1 obstruction,z.2+2,z.1.2+1)
  have hs : Primrec (fun z : Query => join z.1.1 obstruction) :=
    join_prim.comp (fst.comp fst) (const obstruction)
  have hk : Primrec (fun z : Query => z.1.2+1) :=
    nat_add.comp (snd.comp fst) (const 1)
  have hl : Primrec l := hs.pair (snd.pair hk)
  have hu : Primrec u := hs.pair ((nat_add.comp snd (const 2)).pair hk)
  apply (re_and (re_precompose h (raw_prim.comp hl).to_comp)
    (re_precompose (below_re K) hu.to_comp)).of_eq
  intro z
  change (¬fractionalHaemers K (graph (raw (l z))) = 3) ∧ Below K (u z) ↔ _
  rw [raw_three,not_le]
  change (((z.2:ℝ) < ((z.1.2+1:ℕ):ℝ)*val K (join z.1.1 obstruction)) ∧
    ((z.1.2+1:ℕ):ℝ)*val K (join z.1.1 obstruction) < ((z.2+2:ℕ):ℝ)) ↔ _
  rw [sum_value,obstruction_value,Nat.cast_add,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  rfl

theorem window_total (s : GraphInput) (k : ℕ) : ∃ m, window K ((s,k),m) := by
  let y := (k+1:ℝ)*(val K s+3)
  have h₀ : 0 ≤ val K s := (glb K _).2 (lower_zero K _)
  have h : 0 ≤ y-1/2 := by
    unfold y
    nlinarith only [h₀,Nat.cast_nonneg k (α := ℝ)]
  refine ⟨⌊y-1/2⌋₊,?_⟩
  change (⌊y-1/2⌋₊:ℝ) < y ∧ y < ⌊y-1/2⌋₊+2
  constructor <;> linarith only [Nat.floor_le h,Nat.lt_floor_add_one (y-1/2)]

theorem numeric_of_window (h : REPred (window K)) : Numeric K := by
  obtain ⟨f,hf,he⟩ := re_choice h
    (fun p => window_total K p.1 p.2)
  refine ⟨fun s k => f (s,k)+2-3*(k+1),?_,?_⟩
  · exact (nat_sub.to_comp.comp (nat_add.to_comp.comp hf (Computable.const 2))
      (nat_mul.to_comp.comp (Computable.const 3)
        (nat_add.to_comp.comp Computable.snd (Computable.const 1)))).to₂
  · intro s k
    have hw := he (s,k)
    change (f (s,k):ℝ) < (k+1:ℝ)*(val K s+3) ∧
      (k+1:ℝ)*(val K s+3) < (f (s,k):ℝ)+2 at hw
    have h₀ : 0 ≤ val K s := (glb K _).2 (lower_zero K _)
    have hp : 0 ≤ (k+1:ℝ)*val K s := by positivity
    have hl : 3*(k+1) ≤ f (s,k)+2 := by
      have hm : 3*(k+1:ℝ) ≤ (f (s,k):ℝ)+2 := by linarith only [hp,hw.2]
      exact_mod_cast hm
    rw [Nat.cast_sub hl]
    push_cast
    constructor <;> linarith only [hw.1,hw.2]

theorem numeric_of_three (h : REPred (fun s => ¬IsThree K s)) : Numeric K :=
  numeric_of_window K (window_re K h)

theorem order_of_numeric (h : Numeric K) : REPred (fun p => ¬Order K p) := by
  obtain ⟨f,hf,h⟩ := h
  let P (z : Pair × ℕ) := f z.1.2 z.2 + 2 ≤ f z.1.1 z.2
  have hp : ComputablePred P := by
    have hd : PrimrecPred (fun z : ℕ × ℕ => z.1+2 ≤ z.2) :=
      nat_le.comp (nat_add.comp fst (const 2)) snd
    have h₁ : Computable (fun z : Pair × ℕ => f z.1.2 z.2) :=
      hf.comp (Computable.snd.comp Computable.fst) Computable.snd
    have h₂ : Computable (fun z : Pair × ℕ => f z.1.1 z.2) :=
      hf.comp (Computable.fst.comp Computable.fst) Computable.snd
    exact ComputablePred.computable_of_manyOneReducible
      ⟨_,h₁.pair h₂,fun _ => Iff.rfl⟩ hd.computablePred
  apply (re_computable_exists hp).of_eq
  rintro ⟨s,t⟩
  change (∃ k, f t k + 2 ≤ f s k) ↔ ¬ val K s ≤ val K t
  rw [not_le]
  constructor
  · rintro ⟨k,hk⟩
    have he : (f t k:ℝ)+2 ≤ f s k := by exact_mod_cast hk
    apply lt_of_mul_lt_mul_left _ (show (0:ℝ) ≤ k+1 by positivity)
    linarith only [he,(h t k).1,(h s k).2]
  · intro ht
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt (show 0 < (val K s-val K t)/4 by
      exact div_pos (sub_pos.mpr ht) (by norm_num))
    have hm := (div_lt_iff₀ (by positivity)).mp hk
    have he : (f t k:ℝ)+2 ≤ f s k := by
      linarith only [hm,(h t k).2,(h s k).1]
    exact ⟨k,by exact_mod_cast he⟩

theorem equality_of_order (h : REPred (fun p => ¬Order K p)) :
    REPred (fun p => ¬Equal K p) := by
  obtain ⟨f,hf,he⟩ := equality_to_order K
  exact (re_precompose h hf).of_eq (fun p => (not_congr (he p)).symm)

theorem three_of_equality (h : REPred (fun p => ¬Equal K p)) :
    REPred (fun s => ¬IsThree K s) := by
  apply (re_precompose h (Computable.id.pair (Computable.const obstruction))).of_eq
  intro s
  change ¬ val K s = val K obstruction ↔ ¬ val K s = 3
  rw [obstruction_value]

theorem numeric_iff_three :
    Numeric K ↔ REPred (fun s => ¬IsThree K s) :=
  ⟨fun h => three_of_equality K (equality_of_order K (order_of_numeric K h)),
    numeric_of_three K⟩

theorem numeric_iff_order :
    Numeric K ↔ REPred (fun p => ¬Order K p) :=
  ⟨order_of_numeric K,fun h => numeric_of_three K (three_of_equality K (equality_of_order K h))⟩

theorem numeric_iff_equality :
    Numeric K ↔ REPred (fun p => ¬Equal K p) :=
  ⟨fun h => equality_of_order K (order_of_numeric K h),
    fun h => numeric_of_three K (three_of_equality K h)⟩

end
end RankUniversal.Graphs.Strict
