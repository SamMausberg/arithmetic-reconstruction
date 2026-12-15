import Arithmetic.Rank.Decidability.RankSigmaHorner

/-!
Rationality and algebraicity on coded noncommutative rank problems
are in Σ³₀ over every field. The proof uses only the characteristic
for checking finite certificates.
-/
namespace RankUniversal.Postfix
open Primrec Coeff
noncomputable section

namespace Horner
def Tiny (k : ℕ) (p : Pair) :=
  (k+1)*p.1.1 < (k+1)*p.1.2+p.2 ∧ (k+1)*p.1.2 < (k+1)*p.1.1+p.2

theorem tiny_prim {A : Type*} [Primcodable A] {k : A → ℕ} {p : A → Pair}
    (hk : Primrec k) (hp : Primrec p) : PrimrecPred (fun a => Tiny (k a) (p a)) := by
  have ha := nat_mul.comp (nat_add.comp hk (const 1)) (fst.comp (fst.comp hp))
  have hb := nat_mul.comp (nat_add.comp hk (const 1)) (snd.comp (fst.comp hp))
  exact (nat_lt.comp ha (nat_add.comp hb (snd.comp hp))).and
    (nat_lt.comp hb (nat_add.comp ha (snd.comp hp)))

theorem tiny_iff (k : ℕ) (p : Pair) (hp : 0 < p.2) :
    Tiny k p ↔ |signed ℝ p.1 / p.2| < 1/(k+1:ℝ) := by
  rw [abs_div,abs_of_nonneg (show (0:ℝ) ≤ p.2 from Nat.cast_nonneg _),
    div_lt_div_iff₀ (Nat.cast_pos.mpr hp) (by positivity),one_mul,
    show |signed ℝ p.1| * (k+1:ℝ) = |signed ℝ p.1 * (k+1:ℝ)| by
      rw [abs_mul,abs_of_pos (show (0:ℝ) < k+1 by positivity)],abs_lt,signed]
  have he : Tiny k p ↔ (k+1:ℝ)*p.1.1 < (k+1:ℝ)*p.1.2+p.2 ∧
      (k+1:ℝ)*p.1.2 < (k+1:ℝ)*p.1.1+p.2 := by
    unfold Tiny
    exact_mod_cast Iff.rfl
  rw [he]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem small : PrimrecPred (fun z : Code × ℕ × Witness =>
    0 < z.2.2.1 ∧ |fn z.1 (ratio z.2.2)| < 1/(z.2.1+1:ℝ)) := by
  have hw : Primrec (fun z : Code × ℕ × Witness => z.2.2) := snd.comp snd
  apply ((nat_lt.comp (const 0) (fst.comp hw)).and
    (tiny_prim (fst.comp snd) (calc_prim.comp fst hw))).of_eq
  intro z
  apply and_congr_right
  intro hp
  obtain ⟨h₁,h₂⟩ := calculation z.1 z.2.2 hp
  rw [h₂,tiny_iff _ _ h₁]

def algebraic : RootTest Code (IsAlgebraic ℤ) where
  fn := fn
  ok l := poly l ≠ 0
  correct x := by
    constructor
    · rintro ⟨p,hp,h⟩
      obtain ⟨l,rfl⟩ := onto p
      exact ⟨l,hp,h⟩
    · rintro ⟨l,hl,h⟩
      exact ⟨poly l,hl,h⟩
  cont l := (poly l).continuous_aeval
  valid := nonzero_prim
  small := small

def linear (z : ℕ × ℕ) : Code := [(0,z.1),(z.2+1,0)]

theorem linear_prim : Primrec linear :=
  list_cons.comp ((const 0).pair fst)
    (list_cons.comp ((nat_add.comp snd (const 1)).pair (const 0)) (const []))

theorem linear_eq (z : ℕ × ℕ) (x : ℝ) :
    fn (linear z) x = 0 ↔ x = (z.1:ℝ)/(z.2+1:ℝ) := by
  rw [eq_div_iff (by positivity)]
  simp only [linear,fn_cons,show fn [] x = 0 by simp [fn,poly],signed]
  push_cast
  constructor <;> intro h <;> linarith only [h]

def rational : RootTest (ℕ × ℕ) RationalValue where
  fn z := fn (linear z)
  ok z := z.1 = z.1
  correct x := by
    constructor
    · rintro ⟨a,d,hd,h⟩
      cases d with
      | zero => omega
      | succ d => exact ⟨(a,d),rfl,(linear_eq _ _).mpr (by simpa using h)⟩
    · rintro ⟨z,_,h⟩
      exact ⟨z.1,z.2+1,Nat.succ_pos _,by simpa using (linear_eq z x).mp h⟩
  cont z := (poly (linear z)).continuous_aeval
  valid := Primrec.eq.comp fst fst
  small := small.comp ((linear_prim.comp fst).pair snd)

end Horner

variable (K : Type*) [Field K]

theorem rationality_upper : SigmaThree (PropertyAt K RationalValue) :=
  Horner.rational.upper K

theorem algebraicity_upper : SigmaThree (PropertyAt K (IsAlgebraic ℤ)) :=
  Horner.algebraic.upper K

end
end RankUniversal.Postfix
