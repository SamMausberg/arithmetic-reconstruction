import Arithmetic.Arrangements.ExactSequences.VirtualCompile
import Arithmetic.Rank.Decidability.RankStrictUpper

/-! Reduction to the uniform scalar certificate verifier. -/
noncomputable section
namespace Virtual.Syntax.Laws
open NCPoly Primrec RankUniversal.Postfix RankGap.Ternary.Compile

variable {R S : Type*} [Ring R] [Ring S]

def system (L : Laws) (x : Input) (c : ℕ) : Instance :=
  (c,1,(L.polys x).length,[(L.polys x).map (serialize _root_.id)])

theorem system_prim (L : Laws) : Primrec₂ L.system := by
  have h : Primrec fun x => (L.polys x).length :=
    (list_length.comp L.print).of_eq fun _ => List.length_map _
  exact Primrec₂.mk (snd.pair ((const 1).pair ((h.comp fst).pair
    (list_cons.comp (L.print.comp fst) (const [])))))

theorem entry (L : Laws) (x : Input) (c : ℕ) (V : Fin (c+1) → R)
    (i : Fin 1) (j : Fin (L.polys x).length) :
    eval V (matrix (L.system x c) i j) =
    eval (fun k => V (index c k)) ((L.polys x).get j) := by
  have he : word (L.system x c) i j = serialize _root_.id ((L.polys x).get j) := by
    obtain rfl := Fin.eq_zero i
    simp [word,system,List.getD]
  unfold matrix
  simp only [Matrix.of_apply,he]
  exact eval_serialize _root_.id c _ V

theorem system_iff (L : Laws) (x : Input) (c : ℕ) (K : Type*) [Field K] (d : ℕ) :
    HasSolution (matrix (L.system x c)) K d ↔
    ∃ V : Fin (c+1) → Block (Fin d) K, L.holds x (fun k => V (index c k)) := by
  constructor
  · rintro ⟨V,h⟩
    refine ⟨V,fun p hp => ?_⟩
    obtain ⟨j,rfl⟩ := List.get_of_mem hp
    rw [←entry L x c V 0 j]
    exact h _ _
  · rintro ⟨V,h⟩
    refine ⟨V,fun i j => ?_⟩
    rw [entry]
    exact h _ (List.get_mem _ _)

theorem eval_map (g : R →+* S) (V : ℕ → R) (p : Expr ℕ) :
    eval (g ∘ V) p = g (eval V p) := by
  induction p <;> simp [eval, *]

theorem map {L : Laws} {x : Input} {V : ℕ → R} (h : L.holds x V)
    (g : R →+* S) : L.holds x (g ∘ V) := by
  intro p hp
  rw [eval_map,h p hp,map_zero]

theorem stabilizes (p : Expr ℕ) (V : ℕ → R) :
    ∃ b, ∀ c : ℕ, b ≤ c → eval (fun i => V (min i c)) p = eval V p := by
  induction p with
  | var i => exact ⟨i,fun c h => congrArg V (min_eq_left h)⟩
  | nat _ => exact ⟨0,fun _ _ => rfl⟩
  | neg _ ih =>
    obtain ⟨b,h⟩ := ih
    exact ⟨b,fun c hc => congrArg Neg.neg (h c hc)⟩
  | add _ _ ih jh | mul _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨max a b,fun c hc => ?_⟩
    simp only [eval,ha c ((le_max_left a b).trans hc),hb c ((le_max_right a b).trans hc)]

theorem truncate {L : Laws} {x : Input} {V : ℕ → R} (h : L.holds x V) :
    ∃ c, ∃ X : Fin (c+1) → R, L.holds x (fun k => X (index c k)) := by
  choose b hb using fun p => stabilizes p V
  let c := ((L.polys x).map b).sum
  refine ⟨c,fun i => V i.val,fun p hp => ?_⟩
  have hl : b p ≤ c := List.single_le_sum (fun _ _ => Nat.zero_le _)
    _ (List.mem_map_of_mem hp)
  exact (hb p c hl).trans (h p hp)

theorem solve {L : Laws} {x : Input} {K : Type*} [Field K]
    {V : ℕ → K} (h : L.holds x V) : ∃ c, Solvable K (L.system x c) := by
  obtain ⟨c,Y,hY⟩ := truncate (map h (Matrix.scalar (Fin 1)))
  exact ⟨c,1,Nat.one_pos,(system_iff _ _ _ _ _).mpr ⟨Y,hY⟩⟩

end Virtual.Syntax.Laws
