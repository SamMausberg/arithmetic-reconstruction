import Arithmetic.Rank.Machines.RankCellsCapture
import Arithmetic.Rank.Machines.RankCellsPrimitive

/-!
The sampling cells are read from the values alone. For each prime
take the least exponent r that clears the normalized denominator by
a power of four, then keep the first coordinate of r under unpairing.
-/
namespace RankUniversal.Cells
open Tape Graphs Graphs.Strict Filter Primrec
open Calendar (prime prime_prim)
open scoped Topology
noncomputable section

def precision (z : ℝ) := sInf {t : ℕ | ∃ a : ℕ, z = (a:ℝ)/4^t}

theorem precision_eq {a t : ℕ} (h : t ≠ 0 → a % 2 = 1) :
    precision ((a:ℝ)/4^t) = t := by
  let s := {n : ℕ | ∃ b : ℕ, (a:ℝ)/4^t = (b:ℝ)/4^n}
  have ht : t ∈ s := ⟨a,rfl⟩
  refine le_antisymm (Nat.sInf_le ht) ?_
  obtain ⟨b,hb⟩ := Nat.sInf_mem (Set.nonempty_of_mem ht)
  change t ≤ sInf s
  by_contra! h'
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h'
  have hh : t = sInf s + (k+1) := by omega
  rw [eq_comm,div_eq_div_iff (by positivity) (by positivity)] at hb
  have he : b*4^t = a*4^(sInf s) := by exact_mod_cast hb
  rw [hh,pow_add,mul_comm ((4:ℕ)^(sInf s)),← mul_assoc] at he
  have ha := Nat.eq_of_mul_eq_mul_right (show 0 < 4^(sInf s) by positivity) he
  have ho := h (by omega)
  rw [← ha,pow_succ,← mul_assoc] at ho
  omega

def cell (g : GraphInput) (i : ℕ) := (precision (gap g i)).unpair.1

def Cofinal (g : GraphInput) := ∀ e N : ℕ, ∃ i ≥ N, cell g i = e

def Reaches (g : GraphInput) (e : ℕ) (x : ℝ) :=
  ∀ U ∈ 𝓝 x, ∀ᶠ i in atTop, cell g i = e → gap g i ∈ U

structure Partition (g : GraphInput) (x : ℕ → ℝ) : Prop where
  effective : Effective.{0} g
  attained : ∀ (K : Type) [Field K], Attained K g
  gaps : ExactGaps g
  labels : Primrec (cell g)
  infinite : Cofinal g
  converges : ∀ e, Reaches g e (x e)
  decreases : ∃ N, ∀ i ≥ N, ∀ j ≥ i, cell g i = cell g j → gap g j ≤ gap g i

theorem realizes {ψ : ℕ → ℕ} (hp : Primrec ψ) :
    ∃ g, Partition g (limit ∘ ψ) := by
  let a (t : ℕ) := digitWord (ψ t.unpair.1) t
  have ha : Primrec a := word_prim.comp (hp.comp (fst.comp unpair)) Primrec.id
  have hl : ∀ t, a t < 4^t := fun t => word_lt _ t
  obtain ⟨g,B,f,hg,ho⟩ := capture.{0} ha hl
  let r (i : ℕ) := f (prime i)
  have hr : Primrec r := hg.primitive.comp prime_prim
  have hm : Monotone r := fun _ _ h =>
    hg.clock ((Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h)
  have ht : Tendsto r atTop atTop := hg.unbounded.comp primes_tendsto
  have he (i : ℕ) : cell g i = (r i).unpair.1 := by
    rw [cell,hg.scaled]
    have hh : ∀ t : ℕ, t ≠ 0 → a t % 2 = 1 := by
      rintro (_|t) h
      · contradiction
      · exact word_odd _ _
    rw [precision_eq (hh _)]
  have hv (i : ℕ) : gap g i = partialValue (ψ (cell g i)) (r i) := by
    rw [he,hg.scaled]
    rfl
  refine ⟨g,hg.effective ha hl,hg.attained,hg.gaps ha,
    (fst.comp (unpair.comp hr)).of_eq (fun i => (he i).symm),?_,?_,?_⟩
  · intro e N
    obtain ⟨i,hi⟩ := ho (Nat.pair e (r N+1))
    change r i = _ at hi
    have h : r N+1 ≤ r i := hi.symm ▸ Nat.right_le_pair _ _
    have hn : N ≤ i := by
      by_contra! hn
      have := hm hn.le
      omega
    exact ⟨i,hn,by rw [he,hi,Nat.unpair_pair]⟩
  · intro e U hU
    filter_upwards [((convergence (ψ e)).comp ht).eventually hU] with i hi
    intro hi'
    rw [hv,hi']
    exact hi
  · obtain ⟨N,hN⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop 1))
    refine ⟨N,?_⟩
    intro i hi j hj hij
    rw [hv,hv,hij]
    have hi' := hN i hi
    have hj' := hN j (hi.trans hj)
    have hh := (strict (ψ (cell g j))).antitone (Nat.sub_le_sub_right (hm hj) 1)
    simpa only [Nat.sub_add_cancel hi',Nat.sub_add_cancel hj'] using hh

end
end RankUniversal.Cells
