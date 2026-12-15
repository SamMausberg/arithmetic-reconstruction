import Arithmetic.Rank.Comparisons.RankHomSpectrum
import Arithmetic.Arrangements.Orbits.OrbitAffine

/-! Effective affine reduction of signed pairs to universal rank tests.
The polynomial-test order and the all-target Hom order coincide. -/
namespace RankIneq.Pairs
open RankUniversal Triples RankHom RankLoop Primrec Filter
open RankUniversal.Calendar (FieldAt prime)
noncomputable section

def read (K : Type) [Field K] (n : ℕ) (L : Signs) : Pair (Fin n) K :=
  fun t => Matrix.of fun i j => sign K L.1 t i j - sign K L.2 t i j

def Ordered (K : Type) [Field K] (s : Signed) :=
  RankLoop.Order (read K s.1 s.2.1) (read K s.1 s.2.2)

def Tested (K : Type) [Field K] (s : Signed) :=
  Orbit.Words.Tests (read K s.1 s.2.1) (read K s.1 s.2.2)

theorem tests (K : Type) [Field K] (s : Signed) :
    Tested K s ↔ Ordered K s := Orbit.Words.tests_iff _ _

def next (L : Support) : Support := L.map fun x => (x.1+1,x.2)
def augment (n : ℕ) (L : Signs) : Signs :=
  (((List.range n).map (fun i => (0,i,i))) ++ next L.1,next L.2)

def comparison (s : Signed) : Input :=
  task (s.1,augment s.1 s.2.1,augment s.1 s.2.2)

theorem next_prim : Primrec next :=
  list_map Primrec.id (Primrec₂.mk ((nat_add.comp (fst.comp snd) (const 1)).pair
    (snd.comp snd)))

theorem augment_prim : Primrec₂ augment :=
  Primrec₂.mk ((list_append.comp (list_map (list_range.comp fst)
    (Primrec₂.mk ((const 0).pair (snd.pair snd))))
    (next_prim.comp (fst.comp snd))).pair (next_prim.comp (snd.comp snd)))

theorem comparison_prim : Primrec comparison :=
  task_prim.comp (fst.pair ((augment_prim.comp fst (fst.comp snd)).pair
    (augment_prim.comp fst (snd.comp snd))))

theorem mem_next (L : Support) (t i j : ℕ) : (t+1,i,j) ∈ next L ↔ (t,i,j) ∈ L := by
  rw [next,List.mem_map]
  constructor
  · rintro ⟨⟨u,a,b⟩,h,he⟩
    simp only [Prod.mk.injEq,Nat.add_right_cancel_iff] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    exact h
  · exact fun h => ⟨(t,i,j),h,rfl⟩

theorem affine (K : Type) [Field K] (n : ℕ) (L : Signs) (t : Fin 3) (i j : Fin n) :
    Orbit.Words.affine (read K n L) (finSuccEquiv 2 t) i j =
      Triples.coeff K n (augment n L) t i j := by
  refine Fin.cases ?_ (fun k => ?_) t
  · simp [Orbit.Words.affine,Orbit.Words.linearWord,Triples.coeff,augment,sign,next,
      Matrix.one_apply,Fin.val_inj,eq_comm]
  · simp [Orbit.Words.affine,Orbit.Words.linearWord,Orbit.Words.value,read,Triples.coeff,
      augment,sign,mem_next]

theorem equivalent (K : Type) [Field K] (s : Signed) :
    Holds K (comparison s) ↔ Ordered K s := by
  rw [comparison,holds,Ordered,Orbit.Words.equivalence,←RankHom.order_iff]
  exact (move_order (finSuccEquiv 2) (Equiv.refl (Fin s.1))
    (affine K s.1 s.2.1) (affine K s.1 s.2.2)).symm

theorem upper (K : Type) [Field K] : REPred (fun s => ¬ Ordered K s) :=
  (re_precompose (RankIneq.upper K) comparison_prim.to_comp).of_eq fun s =>
    not_congr (equivalent K s)

theorem prime_upper (s : Signed) : REPred (fun n => ¬ Ordered (FieldAt n) s) :=
  (RankIneq.prime_upper (comparison s)).of_eq fun n => not_congr (equivalent (FieldAt n) s)

theorem spreads (s : Signed) (h : ¬ Ordered ℚ s) :
    ∀ᶠ n in atTop, ¬ Ordered (FieldAt n) s := by
  have h₀ : ¬ Holds ℚ (comparison s) := (not_congr (equivalent ℚ s)).mpr h
  filter_upwards [RankIneq.spreads h₀] with n hn
  exact (not_congr (equivalent (FieldAt n) s)).mp hn

end
end RankIneq.Pairs
