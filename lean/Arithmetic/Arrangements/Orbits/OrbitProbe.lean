import Arithmetic.Arrangements.Orbits.OrbitWords

/-! A single finite simultaneous-similarity probe from a pencil test. -/
noncomputable section
namespace Orbit.Words
open RankLoop Module LinearMap
variable {K : Type} [Field K] {D ι Y Z : Type}
   [Fintype D] [DecidableEq D] [Fintype ι] [Fintype Y]
   {A : Pair D K} {w : ι → Word} {T : ι → Matrix Y Z K} {r : ℕ}
   (e : space A w T ≃ₗ[K] (Fin r → K))

def target := RankLoop.tester e e (transition A w T)

def readMap (l : Word) : (Fin r → K) →ₗ[K] Y → K where
  toFun x := (e.symm x).val l
  map_add' x y := by rw [map_add]; rfl
  map_smul' c x := by rw [map_smul]; rfl

def readAt (l : Word) : Matrix Y (Fin r) K := (readMap e l).toMatrix'

theorem read_apply (l : Word) (x : Fin r → K) :
    (readAt e l).mulVec x = (e.symm x).val l := by
  change Matrix.toLin' ((readMap e l).toMatrix') x = _
  rw [Matrix.toLin'_toMatrix']
  rfl

theorem read_column (l : Word) (M : Matrix (Fin r) D K) (i : Y) (j : D) :
    (readAt e l * M) i j = (e.symm (fun a => M a j)).val l i :=
  congrFun (read_apply e l _) i

theorem read_shift (l : Word) (a : Fin 2) :
    readAt e (l ++ [a]) = readAt e l * target e a := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := e.surjective x
  rw [Matrix.toLin'_apply,Matrix.toLin'_apply,←Matrix.mulVec_mulVec,read_apply,
    e.symm_apply_apply,target,tester_apply,read_apply,e.symm_apply_apply]
  rfl

def derived (j : D) : Null A w T →ₗ[K] space A w T :=
  (record A w T j).codRestrict _ (recorded _ _ _ j)

def send : Null A w T →ₗ[K] Matrix (Fin r) D K where
  toFun q := Matrix.of fun i j => e (derived j q) i
  map_add' q p := by ext; simp
  map_smul' c q := by ext; simp

theorem read_send (q : Null A w T) (l : Word) :
    (readAt e l * send e q) = q.val * value A l := by
  ext i j
  rw [read_column]
  change (e.symm (e (derived j q))).val l i = _
  rw [e.symm_apply_apply]
  rfl

theorem detected (M N : Matrix (Fin r) D K)
    (h : ∀ l, readAt e l * M = readAt e l * N) : M = N := by
  ext i j
  have he : e.symm (fun a => M a j) = e.symm (fun a => N a j) := by
    apply Subtype.ext
    funext l y
    exact (read_column e l M y j).symm.trans
      ((Matrix.ext_iff.mpr (h l) y j).trans (read_column e l N y j))
  exact congrFun (e.symm.injective he) i

def transfer : Null A w T →ₗ[K] RankLoop.Hom A (target e) :=
  (send e).codRestrict _ (fun q i => by
    apply detected e
    intro l
    rw [← Matrix.mul_assoc,read_send,← Matrix.mul_assoc,← read_shift,read_send,
      append,Matrix.mul_assoc])

theorem transfer_inj : Function.Injective (transfer e) := by
  intro x y h
  have he : send e x = send e y := congrArg Subtype.val h
  have hh := congrArg (fun M => readAt e [] * M) he
  exact Subtype.ext (by simpa [read_send] using hh)

end Orbit.Words
