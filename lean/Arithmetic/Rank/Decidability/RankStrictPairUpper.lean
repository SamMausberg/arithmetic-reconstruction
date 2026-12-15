import Arithmetic.Rank.Decidability.RankStrictQuantifiers
import Arithmetic.Rank.Decidability.RankStrictPair

/-!
The comparison and equality of two fractional Haemers values lie in
Π²₀. A failure of comparison is witnessed by a rational threshold met
strictly on the right and missed on the left.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec
noncomputable section

abbrev Pair := GraphInput × GraphInput

def pairCode := Denumerable.ofNat Pair

variable (K : Type*) [Field K]

def PairOrder (n : ℕ) := Order K (pairCode n)
def PairEqual (n : ℕ) := Equal K (pairCode n)

theorem order_failure (p : Pair) :
    ¬Order K p ↔ ∃ q : ℕ × ℕ, Below K (p.2,q) ∧ ¬Below K (p.1,q) := by
  constructor
  · intro h
    have ht : val K p.2 < val K p.1 := lt_of_not_ge h
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (sub_pos.mpr ht)
    have hpos : 0 ≤ val K p.2 := (glb K _).2 (lower_zero K _)
    let y := (m+1:ℝ)*val K p.2
    have hh := Nat.lt_floor_add_one y
    have hl := Nat.floor_le (show 0 ≤ y by unfold y; positivity)
    have hd := (div_lt_iff₀ (show (0:ℝ) < m+1 by positivity)).mp hm
    refine ⟨(⌊y⌋₊+1,m+1),?_,?_⟩
    · change ((m+1:ℕ):ℝ)*val K p.2 < ((⌊y⌋₊+1:ℕ):ℝ)
      simpa only [Nat.cast_add,Nat.cast_one] using hh
    · change ¬ ((m+1:ℕ):ℝ)*val K p.1 < ((⌊y⌋₊+1:ℕ):ℝ)
      push_cast
      unfold y at *
      linarith only [hd,hl]
  · rintro ⟨q,h₁,h₂⟩ h
    exact h₂ ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg q.2)).trans_lt h₁)

theorem order_upper : PiTwo (PairOrder K) := by
  let f (z : ℕ × ℕ × ℕ) : Input := ((pairCode z.1).2,z.2)
  let g (z : ℕ × ℕ × ℕ) : Input := ((pairCode z.1).1,z.2)
  have hf : Primrec f := (snd.comp ((Primrec.ofNat Pair).comp fst)).pair snd
  have hg : Primrec g := (fst.comp ((Primrec.ofNat Pair).comp fst)).pair snd
  have h := sigma_difference (re_precompose (below_re K) hf.to_comp)
    (re_precompose (below_re K) hg.to_comp)
  have he : (fun n => ¬PairOrder K n) =
      (fun n => ∃ q, Below K (f (n,q)) ∧ ¬Below K (g (n,q))) :=
    funext fun n => propext (order_failure K (pairCode n))
  rw [PiTwo,he]
  exact h

theorem equality_upper : PiTwo (PairEqual K) := by
  let f (n : ℕ) := Encodable.encode (toOrder (pairCode n))
  have hf : Primrec f :=
    Primrec.encode.comp (toOrder_prim.comp (Primrec.ofNat Pair))
  have he : PairEqual K = fun n => PairOrder K (f n) := by
    funext n
    apply propext
    unfold f
    rw [PairOrder,pairCode,Denumerable.ofNat_encode]
    let p := pairCode n
    change val K p.1 = val K p.2 ↔
      val K (join (link p.1 p.2) (link p.1 p.2)) ≤ val K (join p.1 p.2)
    rw [sum_value,sum_value,max_value]
    rcases le_total (val K p.1) (val K p.2) with h|h
    · rw [max_eq_right h]
      constructor <;> intro ha <;> linarith
    · rw [max_eq_left h]
      constructor <;> intro ha <;> linarith
  rw [he]
  exact (order_upper K).precompose hf.to_comp

end
end RankUniversal.Graphs.Strict
