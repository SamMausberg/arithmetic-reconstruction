import Arithmetic.Rank.Decidability.RankGraphComplete
import Arithmetic.Rank.Decidability.RankSigmaDivisor

/-!
No limit-computable function of the graph bounds the exact reduced
denominator on the finite-attainment class. A single sequence witnesses
this simultaneously over every field. Over infinite fields the denominator
is the smallest attaining block size for this sequence.
-/
universe u
namespace RankUniversal.Graphs
open Postfix RankGap.Graph922
noncomputable section

variable (K : Type*) [Field K]

def AtSize (s : GraphInput) (n : ℕ) :=
  0 < n ∧ ∃ r ∈ rankSet K (graph s) n, fractionalHaemers K (graph s) = (r:ℝ)/n

structure SizeWitness (s : GraphInput) (m : ℕ) : Prop where
  attained : ∃ n, AtSize K s n
  rational : ∃ r : ℕ, fractionalHaemers K (graph s) = (r:ℝ)/m
  reduced : ∀ r n : ℕ, 0 < n → fractionalHaemers K (graph s) = (r:ℝ)/n → m ∣ n
  exact_size : Infinite K → AtSize K s m

theorem SizeWitness.divides {s : GraphInput} {m n : ℕ} (h : SizeWitness K s m)
    (hn : AtSize K s n) : m ∣ n := by
  obtain ⟨hp,r,_,hr⟩ := hn
  exact h.reduced r n hp hr

theorem SizeWitness.least [Infinite K] {s : GraphInput} {m : ℕ} (h : SizeWitness K s m) :
    IsLeast {n | AtSize K s n} m :=
  ⟨h.exact_size inferInstance,fun _ hn => Nat.le_of_dvd hn.1 (h.divides K hn)⟩

theorem at_size {s : Instance} {x : ℝ} {n : ℕ} (hn : 0 < n)
    (h : IsGLB (NCPoly.costs K (matrix s)) x) (hr : Realizes K (matrix s) x n) :
    AtSize K (produce s) n := by
  obtain ⟨c,hc,hg⟩ := profile K s n
  obtain ⟨X,hX⟩ := hr
  have he : (c:ℝ)/n = x := by
    apply le_antisymm
    · rw [hX]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hc.2 ⟨X,rfl⟩)) (by positivity)
    · obtain ⟨Y,hY⟩ := hc.1
      exact h.1 ⟨n,hn,Y,by rw [hY]⟩
  refine ⟨hn,_,hg.1,?_⟩
  rw [(effective K).glb s h,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne',he]

def familyGraph (d : Box Unit) (e : ℕ) := produce ((Block.objective d).instanceData e)

theorem family_prim (d : Box Unit) : Primrec (familyGraph d) :=
  produce_prim.comp (Block.objective d).instance_prim

theorem last_size {d : Box Unit} {e j : ℕ} (h : Box.Last (d.closed e).slow j) :
    SizeWitness K (familyGraph d e) (4^(j+1)) := by
  let s := (Block.objective d).instanceData e
  let x := 1-(d.closed e).slow.value
  have hl : IsLeast (NCPoly.costs K (matrix s)) x := by
    rw [reduce_costs]
    unfold x
    rw [h.value]
    exact Polynomial.attained_if_stops _ _ _ h.2
  have he : fractionalHaemers K (graph (familyGraph d e)) = (base s:ℝ)+x :=
    (effective K).glb s hl.isGLB
  constructor
  · obtain ⟨n,hn,X,hX⟩ := hl.1
    exact ⟨n,at_size K hn hl.isGLB ⟨X,hX⟩⟩
  ·
    have hu : 1-(d.closed e).slow.value = x := rfl
    have ht : d.numerator e (j+1) ≤ (base s+1)*4^(j+1) := by
      rw [add_mul,one_mul]
      have := d.numerator_bound e (j+1)
      omega
    refine ⟨(base s+1)*4^(j+1)-d.numerator e (j+1),?_⟩
    rw [he,←hu,h.value,d.reward_eq,Nat.cast_sub ht,Nat.cast_mul,Nat.cast_add,
      Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,sub_div,mul_div_cancel_right₀ _ (by positivity)]
    ring
  · intro r n hn hr
    exact h.divisor (base s) hn (hr.symm.trans he)
  · intro hi
    apply at_size K (by positivity) hl.isGLB
    unfold x
    rw [h.value]
    exact reduced_realizes d K e (j+1)

theorem denominator_growth {b : ℕ → ℕ} (hb : LimitComputable b) :
    ∃ (s : GraphInput) (j : ℕ), b (Encodable.encode s) < j ∧
      ∀ (K : Type u) [Field K], SizeWitness K s (4^(j+1)) := by
  obtain ⟨d,hd⟩ := Box.exists_universal
  obtain ⟨e,j,_,hj,h⟩ := hd.last_exceeds
    (hb.comp (Primrec.encode.comp (family_prim d)).to_comp)
  exact ⟨familyGraph d e,j,hj,fun K _ => last_size K h⟩

theorem vertex_growth {b : ℕ → ℕ} (hb : LimitComputable b) :
    ∃ (s : GraphInput) (j : ℕ), b s.1 < j ∧
      ∀ (K : Type u) [Field K], SizeWitness K s (4^(j+1)) := by
  obtain ⟨s,j,hj,h⟩ := denominator_growth.{u}
    (hb.comp (Primrec.fst.comp (Primrec.ofNat GraphInput)).to_comp)
  exact ⟨s,j,by simpa only [Denumerable.ofNat_encode] using hj,h⟩

end
end RankUniversal.Graphs
