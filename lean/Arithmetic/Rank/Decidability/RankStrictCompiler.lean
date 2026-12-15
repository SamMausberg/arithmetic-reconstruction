import Arithmetic.Rank.Decidability.RankStrictPrint
import Arithmetic.Rank.Ternary.TriCodeTransfer

/-!
A same-size reduction of strict graph comparisons to exact matrix
solutions and attainment at the constant value three.
-/
namespace RankUniversal.Graphs.Strict
open NCPoly Postfix Primrec RankGap.Ternary.Compile RankGap.Graph922
noncomputable section

theorem sumWords_prim : Primrec sumWords := by
  have h : Primrec₂ (fun _ : List Word => fun p : Word × Word =>
      p.1 ++ p.2 ++ [(3,0)]) :=
    Primrec₂.mk (list_append.comp
      (list_append.comp (fst.comp snd) (snd.comp snd)) (const [(3,0)]))
  exact list_foldr Primrec.id (const [(1,0)]) h

variable {α : Type*} [Primcodable α] {s : α → GraphInput} {c i j k : α → ℕ}

theorem productWord_prim (hi : Primrec i) (hj : Primrec j) (hk : Primrec k) :
    Primrec (fun z => productWord (i z) (j z) (k z)) :=
  list_cons.comp ((const 0).pair (Primrec₂.natPair.comp (const 0)
    (Primrec₂.natPair.comp hi hk))) (list_cons.comp
      ((const 0).pair (Primrec₂.natPair.comp (const 1) (Primrec₂.natPair.comp hj hk)))
        (const [(4,0)]))

theorem dotWord_prim (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => dotWord (c z) (i z) (j z)) :=
  sumWords_prim.comp (list_map (list_range.comp hc) (Primrec₂.mk
    (productWord_prim (hi.comp fst) (hj.comp fst) snd)))

theorem entryWord_prim (hs : Primrec s) (hc : Primrec c) (hi : Primrec i) (hj : Primrec j) :
    Primrec (fun z => entryWord (s z) (c z) (i z) (j z)) :=
  list_append.comp (list_append.comp (Primrec.ite (Primrec.eq.comp hi hj) (const [(1,1)])
    (Primrec.ite (Primrec.eq.comp (edge_prim hs hi hj) (const true))
      (PR.singleton ((const 0).pair (Primrec₂.natPair.comp (const 2)
        (Primrec₂.natPair.comp hi hj)))) (const [(1,0)]))) (dotWord_prim hc hi hj))
      (const [(2,0),(3,0)])

theorem system_prim : Primrec₂ system := by
  have hv : Primrec (fun z : GraphInput × ℕ => z.1.1) := fst.comp fst
  exact Primrec₂.mk ((Primrec₂.natPair.comp (const 3) (Primrec₂.natPair.comp hv (nat_add.comp snd hv))).pair
    (hv.pair (hv.pair (list_map (list_range.comp hv) (Primrec₂.mk
      (list_map (list_range.comp (hv.comp fst)) (Primrec₂.mk
        (entryWord_prim (fst.comp (fst.comp fst)) (snd.comp (fst.comp fst))
          (snd.comp fst) snd))))))))

abbrev Input := GraphInput × ℕ × ℕ

def equations (x : Input) :=
  system (repeated x.1 x.2.2) (x.2.1+3)

def three (x : Input) := Three.switch (equations x)

theorem equations_prim : Primrec equations :=
  system_prim.comp (repeated_prim.comp fst (snd.comp snd))
    (nat_add.comp (fst.comp snd) (const 3))

theorem three_prim : Primrec three :=
  Three.switch_primitive.comp equations_prim

variable (K : Type*) [Field K] (x : Input) {n : ℕ}

def WitnessAt (n : ℕ) := ∃ r ∈ rankSet K (graph x.1) n, x.2.2*r < x.2.1*n

theorem equation_spec (hn : 0 < n) :
    HasSolution (matrix (equations x)) K n ↔ WitnessAt K x n := by
  rw [equations,system_solution,strict_iff hn]
  rfl

theorem equation_profile (hn : 0 < n) {r : ℕ}
    (hr : IsLeast (rankSet K (graph x.1) n) r) :
    IsLeast {m | ∃ X : Fin ((equations x).1+1) → Matrix (Fin n) (Fin n) K,
      m = NCPoly.rank (matrix (equations x)) X} (1+x.2.2*r-x.2.1*n) := by
  have h := system_profile _ (x.2.1+3) (repeated_profile hn hr x.2.2)
  rw [add_mul,show 3*n+1+x.2.2*r-(x.2.1*n+3*n) = 1+x.2.2*r-x.2.1*n by omega] at h
  exact h

theorem value_three : fractionalHaemers K (graph (three x)) = 3 :=
  Three.switch_value _ _

theorem at_three (hn : 0 < n) :
    3*n ∈ rankSet K (graph (three x)) n ↔ WitnessAt K x n := by
  rw [three,Three.switch_membership,equation_spec K x hn]

open scoped Classical in
theorem profile_three (hn : 0 < n) :
    IsLeast (rankSet K (graph (three x)) n)
      (3*n + if WitnessAt K x n then 0 else 1) := by
  simpa only [three,equation_spec K x hn] using Three.switch_profile (equations x) K hn

end
end RankUniversal.Graphs.Strict
