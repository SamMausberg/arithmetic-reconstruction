import Arithmetic.Rank.Machines.RankTapeReal
import Arithmetic.Rank.Fields.RankPrimeUpper

/-!
Characterization by slopes of exact primitive-recursively evaluable
spectra. Every graph constructed here has attained values in all
characteristics. The denominator at p divides 4^(2p-1).
-/
namespace RankUniversal.Tape
open Filter Primrec Graphs Graphs.Strict
open Calendar (prime prime_prim prime_prime FieldAt)
open scoped Topology
noncomputable section
universe u

def gap (g : GraphInput) (n : ℕ) :=
  (4:ℝ)^(prime n) * (val ℚ g - val (FieldAt n) g)

def Effective (g : GraphInput) :=
  ∃ q : ℕ → ℕ, Primrec q ∧ ∀ (K : Type u) [Field K] (m : ℕ) [CharP K m], val K g = rat (q m)

theorem primes_tendsto : Tendsto prime atTop atTop :=
  (Nat.nth_strictMono Nat.infinite_setOf_prime).tendsto_atTop

namespace Sample
variable {g : GraphInput} {B : ℕ} {f a : ℕ → ℕ} (h : Sample.{u} g B f a)

def denominator (f : ℕ → ℕ) (m : ℕ) := 4^(m + f m)

theorem denominator_prim (h : Primrec f) : Primrec (denominator f) :=
  Box.power_four.comp (nat_add.comp Primrec.id h)

include h in
theorem unscaled (ha : ∀ i, a i < 4^i) (K : Type u) [Field K] (m : ℕ) [CharP K m] :
    B - val K g = (a (f m):ℝ) / denominator f m := by
  cases Nat.eq_zero_or_pos m with
  | inl hm =>
    subst m
    have hf : f 0 = 0 := Nat.eq_zero_of_le_zero (h.bound 0)
    have hz : a 0 = 0 := by have h' := ha 0; simp at h'; omega
    rw [h.at_zero K,hf,hz,Nat.cast_zero,zero_div,sub_self]
  | inr hm =>
    have he := h.at_pos K m hm
    rw [denominator,Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_comm ((4:ℝ)^m),← div_div]
    exact (eq_div_iff (by positivity)).mpr (by rwa [mul_comm])

include h in
theorem effective (ha : Primrec a) (ha' : ∀ i, a i < 4^i) :
    Effective.{u} g := by
  let D := denominator f
  have hd := denominator_prim h.primitive
  refine ⟨fun i => Nat.pair (B*D i - a (f i)) (D i-1),?_,?_⟩
  · exact pair_prim.comp (nat_sub.comp (nat_mul.comp (const B) hd) (ha.comp h.primitive))
      (nat_sub.comp hd (const 1))
  · intro K _ m _
    have hp : 0 < D m := by unfold D denominator; positivity
    have hp' : 0 < (D m:ℝ) := Nat.cast_pos.mpr hp
    have hs : 0 ≤ val K g :=
      by obtain ⟨k,hk,r,_,hr⟩ := h.attained K; rw [show val K g = _ from hr]; positivity
    have hv : (B:ℝ) - val K g = (a (f m):ℝ) / D m := h.unscaled ha' K m
    have hl : a (f m) ≤ B * D m := by
      have he := (div_le_iff₀ hp').mp (show (a (f m):ℝ) / D m ≤ B from by linarith only [hv,hs])
      exact_mod_cast he
    rw [rat_pair,Nat.cast_sub hl,Nat.cast_mul,Nat.cast_sub hp,Nat.cast_one,sub_add_cancel,
      sub_div,mul_div_cancel_right₀ _ hp'.ne',← hv,sub_sub_cancel]

theorem scaled (h : Sample.{0} g B f a) (n : ℕ) :
    gap g n = (a (f (prime n)):ℝ) / 4^(f (prime n)) := by
  rw [gap,h.at_zero ℚ]
  exact h.at_pos (FieldAt n) _ (prime_prime n).pos

theorem limit {x : ℝ} (h : Sample.{0} g B f a) (ha : Mesh x a) :
    Tendsto (gap g) atTop (𝓝 x) := by
  apply (ha.2.2.comp (h.unbounded.comp primes_tendsto)).congr'
  exact Eventually.of_forall (fun n => (h.scaled n).symm)

end Sample

def ExactGaps (g : GraphInput) :=
  ∃ a : ℕ → ℕ, Primrec a ∧ ∀ i, gap g i = rat (a i)

theorem Sample.gaps {g : GraphInput} {B : ℕ} {f a : ℕ → ℕ} (h : Sample.{0} g B f a)
    (ha : Primrec a) : ExactGaps g := by
  have hh := h.primitive.comp prime_prim
  refine ⟨fun i => Nat.pair (a (f (prime i))) (4^f (prime i)-1),
    pair_prim.comp (ha.comp hh) (nat_sub.comp (Box.power_four.comp hh) (const 1)),?_⟩
  intro i
  rw [rat_quaternary,h.scaled]

theorem characterize {x : ℝ} (hx : x ≤ 1) :
    LimitReal x ↔ ∃ g : GraphInput, Effective.{0} g ∧ ExactGaps g ∧
      (∀ (K : Type) [Field K], Attained K g) ∧ Tendsto (gap g) atTop (𝓝 x) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := mesh hx h
    obtain ⟨g,B,f,hg⟩ := sample.{0} ha.1 ha.2.1
    exact ⟨g,hg.effective ha.1 ha.2.1,hg.gaps ha.1,hg.attained,hg.limit ha⟩
  · rintro ⟨g,_,⟨a,ha,he⟩,_,hl⟩
    exact ⟨a,ha.to_comp,hl.congr' (Eventually.of_forall he)⟩

end
end RankUniversal.Tape
