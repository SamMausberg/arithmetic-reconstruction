import Arithmetic.Rank.Pairs.RankFourPID
import Arithmetic.Rank.Pairs.RankStarOrder

/-! Intertwiners into a split operator split component by component. -/
noncomputable section
namespace RankFour
open Matrix RankLoop Module
open scoped Matrix

variable {D Y K : Type} [Field K]

def pair (M : Matrix D D K) : Pair D K := fun _ => M

variable [Fintype D] [Fintype Y] (A : Matrix D D K) (T : Matrix Y Y K)

theorem column_condition (P : Matrix Y D K) :
    P ∈ Hom (pair A) (pair T) ↔
      ∀ u, (∑ v, A v u • (fun i => P i v)) = T *ᵥ fun i => P i u := by
  have he : P ∈ Hom (pair A) (pair T) ↔ P*A = T*P := ⟨fun h => h 0,fun h _ => h⟩
  rw [he]
  constructor
  · intro h u
    funext i
    simpa [mul_apply,Finset.sum_apply,mulVec,dotProduct,mul_comm] using
      congrArg (fun M : Matrix Y D K => M i u) h
  · intro h
    ext i u
    simpa [mul_apply,Finset.sum_apply,mulVec,dotProduct,mul_comm] using congrFun (h u) i

namespace Split
variable {T} {n : ℕ} (s : Split T.mulVecLin n)

def send (P : Matrix Y D K) (i : s.ι) : Matrix (Fin (s.r i)) D K :=
  Matrix.of fun a u => s.change (fun y => P y u) i a

def gather (Q : ∀ i : s.ι, Matrix (Fin (s.r i)) D K) : Matrix Y D K :=
  Matrix.of fun y u => s.change.symm (fun i a => Q i a u) y

omit [Fintype D] in
@[simp] theorem send_gather (Q : ∀ i : s.ι, Matrix (Fin (s.r i)) D K) :
    s.send (s.gather Q) = Q := by
  funext i
  ext a u
  simp [send,gather]

omit [Fintype D] in
@[simp] theorem gather_send (P : Matrix Y D K) : s.gather (s.send P) = P := by
  ext y u
  simp [send,gather]

theorem sent (P : Matrix Y D K) :
    P ∈ Hom (pair A) (pair T) ↔ ∀ i, s.send P i ∈ Hom (pair A) (pair (s.block i)) := by
  simp only [column_condition]
  have law (v : Y → K) (i : s.ι) : s.change (T *ᵥ v) i = s.block i *ᵥ s.change v i :=
    (s.law v i).symm
  constructor
  · intro h i u
    have he := congrArg (fun x => s.change x i) (h u)
    simpa [send,Finset.sum_apply,law] using he
  · intro h u
    apply s.change.injective
    funext i
    simpa [send,Finset.sum_apply,law] using h i u

def homEquiv : Hom (pair A) (pair T) ≃ₗ[K]
    ∀ i : s.ι, Hom (pair A) (pair (s.block i)) where
  toFun p i := ⟨_,(s.sent A p.val).mp p.property i⟩
  invFun q := ⟨s.gather (fun i => (q i).val),by
    rw [s.sent,s.send_gather]; exact fun i => (q i).property⟩
  left_inv p := Subtype.ext (s.gather_send p.val)
  right_inv q := by
    funext i
    exact Subtype.ext (congrFun (s.send_gather (fun i => (q i).val)) i)
  map_add' p q := by
    funext i
    apply Subtype.ext
    ext a u
    change s.change ((fun y => p.val y u) + (fun y => q.val y u)) i a = _
    rw [map_add]; rfl
  map_smul' c p := by
    funext i
    apply Subtype.ext
    ext a u
    change s.change (c • (fun y => p.val y u)) i a = _
    rw [map_smul]; rfl

theorem dimension : finrank K (Hom (pair A) (pair T)) =
    ∑ i, finrank K (Hom (pair A) (pair (s.block i))) := by
  rw [(s.homEquiv A).finrank_eq,Module.finrank_pi_fintype]

variable [DecidableEq Y]
theorem invertible (h : IsUnit T) (i : s.ι) : IsUnit (s.block i) := by
  classical
  rw [← Matrix.mulVec_surjective_iff_isUnit] at h ⊢
  intro x
  obtain ⟨v,hv⟩ := h (s.change.symm (Pi.single i x))
  exact ⟨s.change v i,by rw [s.law,Matrix.mulVecLin_apply,hv]; simp⟩

theorem shifted (h : IsUnit (T-1)) (i : s.ι) : IsUnit (s.block i - 1) := by
  classical
  rw [← Matrix.mulVec_surjective_iff_isUnit] at h ⊢
  intro x
  obtain ⟨v,hv⟩ := h (s.change.symm (Pi.single i x))
  refine ⟨s.change v i,?_⟩
  rw [Matrix.sub_mulVec,one_mulVec,s.law]
  change (s.change (T *ᵥ v) - s.change v) i = _
  rw [←map_sub]
  rw [Matrix.sub_mulVec,one_mulVec] at hv
  rw [hv]
  simp

end Split
end RankFour
