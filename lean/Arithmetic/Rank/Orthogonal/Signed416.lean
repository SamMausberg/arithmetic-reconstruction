import Arithmetic.Rank.Fittings.Composition
import Arithmetic.Rank.Bounds.RankCorrection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The thirteen signed tests of the 416-vertex construction

The obstruction starts with the three selector relations on each test.
The geometric passage from a graph fitting to these relations is in the text.
-/

namespace RankGap.Orthogonal
namespace Signed416
open Module
noncomputable section

inductive Name
  | ref | A | T | C | D | E | F
  deriving DecidableEq

open Name
abbrev Test := Name × Name × Name

def regular : List Test :=
  [(ref,ref,ref),(A,ref,A),(ref,A,A),(T,ref,T),(ref,T,T),(C,ref,C),(ref,C,C),
    (A,A,D),(ref,D,D),(A,T,E),(A,C,F)]

def allTests := regular ++ [(T,D,E),(C,A,F)]

theorem count :
    (allTests.map Prod.fst).dedup.length = 4 ∧
    (allTests.map (fun p => p.2.1)).dedup.length = 5 ∧
    (allTests.map (fun p => p.2.2)).dedup.length = 7 ∧
    allTests.length = 13 ∧
    6 + (4+5+7)*24 + 2*allTests.length = 416 ∧
    416 + 2 + 24 = 442 := by decide

/-- Eleven ordinary tests and the signed test. The only test left is (T,D,E). -/
def Pass {R : Type*} [Mul R] [Neg R] (x y z : Name → R) :=
  (∀ p ∈ regular, z p.2.2 = y p.2.1 * x p.1) ∧ z F = -(y A * x C)

theorem obstruction (K : Type*) [Field K] {R : Type*} [Ring R] [Algebra K R]
    [FiniteDimensional K R] (h2 : (2:R) ≠ 0)
    (x y z : Name → Rˣ) (h : Pass x y z) : z E ≠ y D * x T := by
  intro hbad
  let X i := (x ref)⁻¹ * x i
  let Y i := (x ref)⁻¹ * ((y ref)⁻¹ * (y i * x ref))
  let Z i := (x ref)⁻¹ * ((y ref)⁻¹ * z i)
  have law (i j k : Name) (he : z k = y j * x i) : Z k = Y j * X i := by
    simp [Z,Y,X,he,mul_assoc]
  have pos (i j k : Name) (hp : (i,j,k) ∈ regular) : Z k = Y j * X i :=
    law i j k (h.1 _ hp)
  have iX : X ref = 1 := inv_mul_cancel _
  have iY : Y ref = 1 := by simp [Y]
  have same (i : Name) (hl : (i,ref,i) ∈ regular) (hr : (ref,i,i) ∈ regular) :
      Y i = X i := by
    have l := pos i ref i hl
    have r := pos ref i i hr
    rw [iY,one_mul] at l
    rw [iX,mul_one] at r
    exact r.symm.trans l
  have eA := same A (by decide) (by decide)
  have eC := same C (by decide) (by decide)
  have eT := same T (by decide) (by decide)
  have eD : Y D = X A * X A := by
    have he := pos ref D D (by decide)
    rw [iX,mul_one] at he
    rw [← he,pos A A D (by decide),eA]
  have ht : X T * X A = X A * X A * X T := by
    rw [← eT, ← pos A T E (by decide), law T D E hbad, eT, eD]
  have hn : Z F = -(Y A * X C) := by
    simp [Z,Y,X,h.2,mul_assoc]
  have ha : X C * X A = -(X A * X C) := by
    rw [← eC, ← pos A C F (by decide), hn, eA, eC]
  exact no_finite_solution K (X A : R) (X C : R) (X T : R) (↑((X T)⁻¹) : R)
    (congrArg Units.val ht) (Units.inv_mul _) (Units.mul_inv _)
    (congrArg Units.val ha) ((X A)*(X C)).isUnit h2

section Relations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V]

def rel (u : (End K V)ˣ) (x y : V) := y = (u : End K V) x

omit [Nontrivial V] in
theorem passing (a b c : (End K V)ˣ)
    (h : FullTest K (rel a) (rel b) (rel c)) : c = b * a :=
  test_composition K _ _ _ a b c (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) h

/-- The joint columns cannot be injective in all thirteen tests. -/
theorem no_full_tests (h2 : (2:K) ≠ 0) (x y z : Name → (End K V)ˣ)
    (h : ∀ p ∈ regular, FullTest K (rel (x p.1)) (rel (y p.2.1)) (rel (z p.2.2)))
    (hn : FullTest K (rel (x C)) (rel (y A)) (rel (-z F))) :
    ¬ FullTest K (rel (x T)) (rel (y D)) (rel (z E)) := by
  have hh : (2:End K V) ≠ 0 := by
    have hi := (algebraMap K (End K V)).injective.ne h2
    simpa only [map_ofNat,map_zero] using hi
  have he : Pass x y z := ⟨fun p hp => passing _ _ _ (h p hp),
    neg_eq_iff_eq_neg.mp (passing _ _ _ hn)⟩
  exact fun hb => obstruction K hh x y z he (passing _ _ _ hb)

end Relations

/-! ## A model with one exceptional test -/

abbrev Idx (N : ℕ) := Fin (2*N)
abbrev Space (K : Type*) (N : ℕ) := Idx N → K

variable {N : ℕ}

def advance (i : Idx N) : Idx N :=
  ⟨if i.val+1 < 2*N then i.val+1 else 0,by split <;> omega⟩

def position (i : Idx N) : Idx N :=
  ⟨if i.val % 2 = 0 then i.val/2 else N+i.val/2,by split <;> omega⟩

theorem advance_inj : Function.Injective (advance (N:=N)) := by
  intro i j he
  have h := congrArg Fin.val he
  simp only [advance] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem position_inj : Function.Injective (position (N:=N)) := by
  intro i j he
  have h := congrArg Fin.val he
  simp only [position] at h
  apply Fin.ext
  split_ifs at h <;> omega

def first (hn : 0 < N) : Idx N := ⟨0,by omega⟩
def middle (hn : 0 < N) : Idx N := ⟨N,by omega⟩
def penult (hn : 0 < N) : Idx N := ⟨2*N-2,by omega⟩
def finalIdx (hn : 0 < N) : Idx N := ⟨2*N-1,by omega⟩

theorem advance_flips (i : Idx N) :
    (advance i).val % 2 = 0 ↔ i.val % 2 ≠ 0 := by
  simp only [advance]
  split <;> omega

theorem outside (i : Idx N) (h : i.val+2 < 2*N) :
    advance (position i) = position (advance (advance i)) := by
  apply Fin.ext
  simp only [advance,position]
  split_ifs <;> omega

theorem at_penult (hn : 0 < N) :
    advance (position (penult hn)) = middle hn ∧
    position (advance (advance (penult hn))) = first hn := by
  constructor <;> apply Fin.ext <;> simp only [advance,position,penult,middle,first] <;>
    split_ifs <;> omega

theorem at_final (hn : 0 < N) :
    advance (position (finalIdx hn)) = first hn ∧
    position (advance (advance (finalIdx hn))) = middle hn := by
  constructor <;> apply Fin.ext <;> simp only [advance,position,finalIdx,middle,first] <;>
    split_ifs <;> try omega
  all_goals contradiction

variable (K : Type*) [Field K]

def asUnit (e : Space K N ≃ₗ[K] Space K N) : (End K (Space K N))ˣ where
  val := e.toLinearMap
  inv := e.symm.toLinearMap
  val_inv := LinearMap.ext e.apply_symm_apply
  inv_val := LinearMap.ext e.symm_apply_apply

def permute {p : Idx N → Idx N} (h : Function.Injective p) : (End K (Space K N))ˣ :=
  asUnit K (LinearEquiv.funCongrLeft K K
    (Equiv.ofBijective p ⟨h,Finite.injective_iff_surjective.mp h⟩))

def signs (N : ℕ) : Space K N ≃ₗ[K] Space K N where
  toFun x i := if i.val % 2 = 0 then x i else -x i
  invFun x i := if i.val % 2 = 0 then x i else -x i
  left_inv := by intro x; funext i; by_cases h : i.val % 2 = 0 <;> simp [h]
  right_inv := by intro x; funext i; by_cases h : i.val % 2 = 0 <;> simp [h]
  map_add' := by intro x y; funext i; simp; split <;> simp [add_comm]
  map_smul' := by intro c x; funext i; simp

abbrev Op (K : Type*) [Field K] (N : ℕ) := (End K (Space K N))ˣ

def model (N : ℕ) : Name → Op K N
  | ref => 1
  | A => permute K advance_inj
  | T => permute K position_inj
  | C => asUnit K (signs K N)
  | D => permute K advance_inj * permute K advance_inj
  | E => permute K position_inj * permute K advance_inj
  | F => asUnit K (signs K N) * permute K advance_inj

def run (u : Op K N) := (u : End K (Space K N))

theorem model_passes (N : ℕ) : Pass (model K N) (model K N) (model K N) := by
  constructor
  · intro p hp
    simp only [regular,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [model]
  · apply Units.ext
    apply LinearMap.ext
    intro x
    funext i
    change (if i.val % 2 = 0 then x (advance i) else -x (advance i)) =
      -(if (advance i).val % 2 = 0 then x (advance i) else -x (advance i))
    simp only [advance_flips]; by_cases h : i.val % 2 = 0 <;> simp [h]

/-- Both exceptional rows interchange the same two input coordinates. -/
theorem pass_iff (hn : 0 < N) (x : Space K N) :
    run K (model K N E) x = run K (model K N D * model K N T) x ↔
      x (first hn) = x (middle hn) := by
  change (fun i => x (advance (position i))) =
    (fun i => x (position (advance (advance i)))) ↔ _
  constructor
  · intro h
    have he := congrFun h (finalIdx hn)
    simpa only [(at_final hn).1,(at_final hn).2] using he
  · intro h
    funext i
    by_cases hi : i.val+2 < 2*N
    · rw [outside i hi]
    have he : i = penult hn ∨ i = finalIdx hn := by
      simp only [Fin.ext_iff,penult,finalIdx]
      omega
    rcases he with rfl | rfl
    · rw [(at_penult hn).1,(at_penult hn).2,h]
    · rw [(at_final hn).1,(at_final hn).2,h]

theorem endpoints (hn : 0 < N) : first hn ≠ middle hn := by
  simp only [first,middle,ne_eq,Fin.ext_iff]
  omega

def error (N : ℕ) : End K (Space K N) :=
  run K (model K N E) - run K (model K N D * model K N T)

def discrepancy (hn : 0 < N) : Space K N →ₗ[K] K :=
  (LinearMap.proj (first hn) : Space K N →ₗ[K] K) -
    (LinearMap.proj (middle hn) : Space K N →ₗ[K] K)

theorem ker_eq (hn : 0 < N) :
    LinearMap.ker (error K N) = LinearMap.ker (discrepancy K hn) := by
  ext x
  simp only [LinearMap.mem_ker,error,discrepancy,LinearMap.sub_apply,sub_eq_zero,
    LinearMap.proj_apply,pass_iff K hn]

theorem defect_dimension (hn : 0 < N) :
    finrank K (LinearMap.ker (error K N)) = 2*N-1 ∧
    finrank K (LinearMap.range (error K N)) = 1 := by
  have hs : Function.Surjective (discrepancy K hn) := by
    intro y
    refine ⟨Pi.single (first hn) y, ?_⟩
    simp [discrepancy,(endpoints hn).symm]
  have h := (discrepancy K hn).finrank_range_add_finrank_ker
  have h' := (error K N).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self,finrank_pi,Fintype.card_fin] at h
  rw [← ker_eq K hn] at h
  rw [finrank_pi,Fintype.card_fin] at h'
  omega

/-! ## Standard symmetric form and the extra direction -/

def pair (x y : Space K N) : K := ∑ i, x i * y i

def Isometry (u : Op K N) := ∀ x y, pair K (run K u x) (run K u y) = pair K x y

theorem permute_iso {p : Idx N → Idx N} (h : Function.Injective p) :
    Isometry K (permute K h) := by
  intro x y
  let e := Equiv.ofBijective p ⟨h,Finite.injective_iff_surjective.mp h⟩
  exact Finset.sum_equiv e (fun _ => by simp) (fun _ _ => rfl)

theorem sign_iso (N : ℕ) : Isometry K (asUnit K (signs K N)) := by
  intro x y
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val % 2 = 0 then x i else -x i) *
    (if i.val % 2 = 0 then y i else -y i) = x i*y i
  split <;> simp

theorem mul_iso {u v : Op K N} (hu : Isometry K u) (hv : Isometry K v) :
    Isometry K (u*v) := by
  intro x y
  exact (hu (run K v x) (run K v y)).trans (hv x y)

theorem model_iso (N : ℕ) (i : Name) : Isometry K (model K N i) := by
  cases i with
  | ref => exact fun _ _ => rfl
  | A => exact permute_iso K advance_inj
  | T => exact permute_iso K position_inj
  | C => exact sign_iso K N
  | D => exact mul_iso K (permute_iso K advance_inj) (permute_iso K advance_inj)
  | E => exact mul_iso K (permute_iso K position_inj) (permute_iso K advance_inj)
  | F => exact mul_iso K (sign_iso K N) (permute_iso K advance_inj)

theorem neg_iso {u : Op K N} (hu : Isometry K u) : Isometry K (-u) := by
  intro x y
  change pair K (-(run K u x)) (-(run K u y)) = _
  rw [←hu x y]
  simp [pair]

def basis (i : Idx N) : Space K N := Pi.single i 1

theorem pair_basis (i : Idx N) (x : Space K N) : pair K (basis K i) x = x i := by
  simp [pair,basis,Pi.single_apply]

theorem basis_pair (i : Idx N) (x : Space K N) : pair K x (basis K i) = x i := by
  simp [pair,basis,Pi.single_apply]

def inside (hn : 0 < N) (i : Idx N) : Space K N :=
  if i = middle hn then 0 else
  if i = first hn then basis K (first hn) + basis K (middle hn) else basis K i

def spare (hn : 0 < N) (i : Idx N) : K := if i = middle hn then 1 else 0

theorem inside_valid (hn : 0 < N) (i : Idx N) :
    run K (model K N E) (inside K hn i) =
      run K (model K N D * model K N T) (inside K hn i) := by
  rw [pass_iff K hn]
  unfold inside
  split_ifs with h g
  · rfl
  · simp [basis,endpoints hn,(endpoints hn).symm]
  · simp [basis,Ne.symm h,Ne.symm g]

theorem pair_add (x y z : Space K N) :
    pair K (x+y) z = pair K x z + pair K y z := by
  simp [pair,add_mul,Finset.sum_add_distrib]

/-- The common form on the input hyperplane has one entry 2 and an unused
coordinate. The latter is replaced below by the spare direction. -/
theorem inside_gram (hn : 0 < N) (i j : Idx N) :
    pair K (inside K hn i) (inside K hn j) =
      if i = j then (if i = middle hn then 0 else if i = first hn then 2 else 1)
      else 0 := by
  have h := endpoints hn
  by_cases im : i = middle hn
  · subst i
    simp [inside,pair]
  by_cases jm : j = middle hn
  · subst j
    simp [inside,pair,im]
  by_cases iz : i = first hn
  · subst i
    rw [inside,if_neg h,if_pos rfl,pair_add,pair_basis,pair_basis]
    by_cases jz : j = first hn
    · subst j
      simp [inside,basis,h,h.symm,one_add_one_eq_two]
    · simp [inside,basis,jm,jz,Ne.symm jm,Ne.symm jz]
  rw [inside,if_neg im,if_neg iz,pair_basis]
  by_cases jz : j = first hn
  · subst j
    simp [inside,basis,im,iz,h]
  · by_cases ij : i = j
    · subst j
      simp [inside,basis,im,iz]
    · simp [inside,basis,jm,jz,ij]

/-- For three axes the fourth slot is identically zero. For four axes
it repeats the first coordinate, as prescribed by the extra reference. -/
abbrev Packet (K : Type*) (N : ℕ) :=
  Space K N × Space K N × Space K N × Space K N × K

def column (extra : Bool) (u v : Op K N) (x : Space K N) (s : K) : Packet K N :=
  (x,run K u x,run K v x,if extra then x else 0,s)

def dot (p q : Packet K N) :=
  pair K p.1 q.1 + pair K p.2.1 q.2.1 + pair K p.2.2.1 q.2.2.1 +
    pair K p.2.2.2.1 q.2.2.2.1 + p.2.2.2.2 * q.2.2.2.2

def weight (extra : Bool) : K := if extra then 4 else 3

theorem column_dot (extra : Bool) {u v : Op K N} (hu : Isometry K u) (hv : Isometry K v)
    (x y : Space K N) (s t : K) :
    dot K (column K extra u v x s) (column K extra u v y t) =
      weight K extra * pair K x y + s*t := by
  simp only [dot,column,hu x y,hv x y]
  cases extra <;> simp [weight,pair] <;> ring

theorem ordinary_gram (extra : Bool) {u v : Op K N} (hu : Isometry K u) (hv : Isometry K v)
    (i j : Idx N) :
    dot K (column K extra u v (basis K i) 0) (column K extra u v (basis K j) 0) =
      if i = j then weight K extra else 0 := by
  rw [column_dot K extra hu hv,pair_basis]
  by_cases h : i = j
  · subst j; simp [basis]
  · simp [basis,h]

def exceptional (extra : Bool) (hn : 0 < N) (i : Idx N) : Packet K N :=
  column K extra (model K N T) (model K N E) (inside K hn i) (spare K hn i)

def normSq (extra : Bool) (hn : 0 < N) (i : Idx N) : K :=
  if i = middle hn then 1 else if i = first hn then weight K extra * 2 else weight K extra

theorem exceptional_gram (extra : Bool) (hn : 0 < N) (i j : Idx N) :
    dot K (exceptional K extra hn i) (exceptional K extra hn j) =
      if i = j then normSq K extra hn i else 0 := by
  rw [exceptional,exceptional,column_dot K extra (model_iso K N T) (model_iso K N E),
    inside_gram]
  by_cases ij : i = j
  · subst j
    simp only
    unfold normSq spare
    split_ifs <;> simp
  · unfold spare
    split_ifs <;> simp_all

theorem weight_four (h2 : (2:K) ≠ 0) : weight K true ≠ 0 := by
  have he : weight K true = (2:K)*2 := by norm_num [weight]
  exact he.symm ▸ mul_ne_zero h2 h2

theorem exceptional_nondegenerate (h2 : (2:K) ≠ 0) {extra : Bool}
    (hw : weight K extra ≠ 0) (hn : 0 < N) (i : Idx N) :
    normSq K extra hn i ≠ 0 := by
  unfold normSq
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero hw h2
  · exact hw

/-- Three graph equations and, in the four-axis variant, the extra reference.
The spare component is unrestricted. -/
def Allowed (extra : Bool) (u v w : Op K N) (p : Packet K N) : Prop :=
  p.2.1 = run K u p.1 ∧ p.2.2.1 = run K v p.2.1 ∧ p.2.2.1 = run K w p.1 ∧
  p.2.2.2.1 = (if extra then p.1 else 0)

def Witness (extra : Bool) (u v w : Op K N) : Prop :=
  ∃ (p : Idx N → Packet K N) (d : Idx N → K),
    (∀ i, Allowed K extra u v w (p i)) ∧ (∀ i, d i ≠ 0) ∧
      ∀ i j, dot K (p i) (p j) = if i = j then d i else 0

theorem ordinary_witness {extra : Bool} (hw : weight K extra ≠ 0)
    {u v w : Op K N} (hu : Isometry K u) (hz : Isometry K w) (h : w = v*u) :
    Witness K extra u v w := by
  refine ⟨fun i => column K extra u w (basis K i) 0,fun _ => weight K extra,
    ?_,fun _ => hw,ordinary_gram K extra hu hz⟩
  subst w
  exact fun _ => ⟨rfl,rfl,rfl,rfl⟩

theorem exceptional_witness (h2 : (2:K) ≠ 0) {extra : Bool}
    (hw : weight K extra ≠ 0) (hn : 0 < N) :
    Witness K extra (model K N T) (model K N D) (model K N E) :=
  ⟨exceptional K extra hn,normSq K extra hn,
    fun i => ⟨rfl,inside_valid K hn i,rfl,rfl⟩,
    exceptional_nondegenerate K h2 hw hn,exceptional_gram K extra hn⟩

def AllWitnesses (extra : Bool) (N : ℕ) : Prop :=
  let g := model K N
  (∀ p ∈ regular, Witness K extra (g p.1) (g p.2.1) (g p.2.2)) ∧
    Witness K extra (g C) (g A) (-g F) ∧ Witness K extra (g T) (g D) (g E)

theorem all_witnesses (h2 : (2:K) ≠ 0) {extra : Bool}
    (hw : weight K extra ≠ 0) (hn : 0 < N) : AllWitnesses K extra N := by
  have h := model_passes K N
  exact ⟨fun p hp => ordinary_witness K hw (model_iso K N _) (model_iso K N _) (h.1 p hp),
    ordinary_witness K hw (model_iso K N _) (neg_iso K (model_iso K N _))
      (by rw [h.2]; apply Units.ext; simp only [Units.val_neg,neg_neg]),
    exceptional_witness K h2 hw hn⟩

theorem three_axes (h2 : (2:K) ≠ 0) (h3 : (3:K) ≠ 0) (hn : 0 < N) :
    AllWitnesses K false N := all_witnesses K h2 h3 hn

theorem four_axes (h2 : (2:K) ≠ 0) (hn : 0 < N) :
    AllWitnesses K true N := all_witnesses K h2 (weight_four K h2) hn

theorem pair_smul (x y : Space K N) (c : K) :
    pair K x (c • y) = c * pair K x y := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _)

theorem pair_add_right (x y z : Space K N) :
    pair K x (y+z) = pair K x y + pair K x z := by
  simp [pair,mul_add,Finset.sum_add_distrib]

def row (p : Packet K N) : Packet K N →ₗ[K] K where
  toFun q := dot K p q
  map_add' := by
    intro x y
    simp only [dot,Prod.fst_add,Prod.snd_add,pair_add_right,mul_add]
    ring
  map_smul' := by
    intro c x
    simp only [dot,Prod.smul_fst,Prod.smul_snd,pair_smul,smul_eq_mul,RingHom.id_apply]
    ring

/-- Split the paired directions into two rank-N blocks. Each row is the
transpose of its column scaled by the inverse of the corresponding norm. -/
theorem split_test {extra : Bool} {u v w : Op K N} (h : Witness K extra u v w) :
    ∃ (p : Fin 2 × Fin N → Packet K N) (r : Fin 2 × Fin N → Packet K N →ₗ[K] K),
      (∀ i, Allowed K extra u v w (p i)) ∧
      (∀ i, ∃ c : K, c ≠ 0 ∧ r i = c • row K (p i)) ∧
      ∀ i j, r i (p j) = if i = j then 1 else 0 := by
  obtain ⟨p,d,hp,hd,he⟩ := h
  let f : Fin 2 × Fin N ≃ Idx N := finProdFinEquiv
  refine ⟨fun i => p (f i),fun i => (d (f i))⁻¹ • row K (p (f i)),
    fun i => hp _,fun i => ⟨_,inv_ne_zero (hd _),rfl⟩,?_⟩
  intro i j
  change (d (f i))⁻¹ * dot K (p (f i)) (p (f j)) = _
  simp only [he,f.injective.eq_iff]
  split <;> simp [hd]

/-! ## The two projection blocks of a test -/

abbrev Block (N : ℕ) := Fin 2 × Fin N

def testColumns (p : Block N → Packet K N) (b : Fin 2) :
    (Fin N → K) →ₗ[K] Packet K N where
  toFun x := ∑ i, x i • p (b,i)
  map_add' := by intro x y; simp [add_smul,Finset.sum_add_distrib]
  map_smul' := by intro c x; simp [Finset.smul_sum,smul_smul]

def testRows (r : Block N → Packet K N →ₗ[K] K) (b : Fin 2) :
    Packet K N →ₗ[K] (Fin N → K) :=
  LinearMap.pi (fun i => r (b,i))

theorem test_blocks (p : Block N → Packet K N) (r : Block N → Packet K N →ₗ[K] K)
    (h : ∀ i j, r i (p j) = if i = j then 1 else 0)
    (b c : Fin 2) (x : Fin N → K) :
    testRows K r b (testColumns K p c x) = if b = c then x else 0 := by
  funext i
  change r (b,i) (∑ j, x j • p (c,j)) = _
  rw [map_sum]
  by_cases hb : b = c
  · subst c
    simp [h]
  · simp [h,hb]

def testVertex (p : Block N → Packet K N) (r : Block N → Packet K N →ₗ[K] K)
    (h : ∀ i j, r i (p j) = if i = j then 1 else 0)
    (b : Fin 2) : Vertex K (Fin N → K) (Packet K N) where
  Q := testColumns K p b
  L := testRows K r b
  diag := fun x => (test_blocks K p r h b b x).trans (if_pos rfl)

theorem test_allowed {extra : Bool} {u v w : Op K N} {p : Block N → Packet K N}
    (h : ∀ i, Allowed K extra u v w (p i)) (b : Fin 2) (x : Fin N → K) :
    Allowed K extra u v w (testColumns K p b x) := by
  change Allowed K extra u v w (∑ j, x j • p (b,j))
  apply Finset.sum_induction
  · rintro y z ⟨a,c,d,e⟩ ⟨f,g,i,j⟩
    simp only [Allowed,Prod.fst_add,Prod.snd_add,map_add]
    exact ⟨congrArg₂ (·+·) a f,congrArg₂ (·+·) c g,congrArg₂ (·+·) d i,
      by rw [e,j]; split <;> simp⟩
  · simp [Allowed]
  · intro i _
    obtain ⟨a,c,d,e⟩ := h (b,i)
    simp only [Allowed,Prod.smul_fst,Prod.smul_snd,map_smul]
    exact ⟨congrArg (x i • ·) a,congrArg (x i • ·) c,congrArg (x i • ·) d,
      by rw [e]; split <;> simp⟩

theorem dot_comm (x y : Packet K N) : dot K x y = dot K y x := by
  have hp (u v : Space K N) : pair K u v = pair K v u :=
    Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  rw [dot,dot,hp x.1,hp x.2.1,hp x.2.2.1,hp x.2.2.2.1,mul_comm x.2.2.2.2]

theorem test_symmetric (p : Block N → Packet K N) (r : Block N → Packet K N →ₗ[K] K)
    (h : ∀ i j, r i (p j) = if i = j then 1 else 0)
    (hr : ∀ i, ∃ c : K, c ≠ 0 ∧ r i = c • row K (p i))
    (b : Fin 2) (x y : Packet K N) :
    dot K ((testVertex K p r h b).P x) y = dot K x ((testVertex K p r h b).P y) := by
  rw [dot_comm]
  change row K y (∑ i, r (b,i) x • p (b,i)) = row K x (∑ i, r (b,i) y • p (b,i))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨c,_,hc⟩ := hr (b,i)
  rw [map_smul,map_smul,hc]
  change c * dot K (p (b,i)) x * dot K y (p (b,i)) =
    c * dot K (p (b,i)) y * dot K x (p (b,i))
  rw [dot_comm K y, dot_comm K x]
  ring

theorem projections {extra : Bool} {u v w : Op K N} (hw : Witness K extra u v w) :
    ∃ V : Fin 2 → Vertex K (Fin N → K) (Packet K N),
      (∀ b x, Allowed K extra u v w ((V b).Q x)) ∧
      (∀ b c, b ≠ c → (V b).forbids (V c)) ∧
      (∀ b, Transfer.rk (V b).P = N) ∧
      (∀ b x y, dot K ((V b).P x) y = dot K x ((V b).P y)) := by
  obtain ⟨p,r,hp,hr,h⟩ := split_test K hw
  refine ⟨testVertex K p r h, test_allowed K hp, ?_, ?_, test_symmetric K p r h hr⟩
  · exact fun b c hn x => (test_blocks K p r h b c x).trans (if_neg hn)
  · intro b
    rw [Transfer.rk_vertex,finrank_pi,Fintype.card_fin]

/-- The fourth coordinate is omitted for the 416-vertex example. -/
def fourth (N : ℕ) : Packet K N →ₗ[K] Space K N where
  toFun p := p.2.2.2.1
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def ambient (extra : Bool) (N : ℕ) : Submodule K (Packet K N) :=
  if extra then ⊤ else LinearMap.ker (fourth K N)

theorem ambient_dimension (extra : Bool) (N : ℕ) :
    finrank K (ambient K extra N) = if extra then 8*N+1 else 6*N+1 := by
  have h : finrank K (Packet K N) = 8*N+1 := by
    simp only [Packet,Space,Idx,Module.finrank_prod,finrank_pi,Fintype.card_fin,finrank_self]
    omega
  cases extra with
  | true => simpa [ambient] using h
  | false =>
    have hs : Function.Surjective (fourth K N) :=
      fun x => ⟨(0,0,0,x,0),rfl⟩
    have he := (fourth K N).finrank_range_add_finrank_ker
    rw [h,LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi,Fintype.card_fin] at he
    change finrank K (LinearMap.ker (fourth K N)) = 6*N+1
    omega

theorem allowed_mem {extra : Bool} {u v w : Op K N} {x : Packet K N}
    (h : Allowed K extra u v w x) : x ∈ ambient K extra N := by
  cases extra
  · exact h.2.2.2
  · exact Submodule.mem_top

def restrictVertex (extra : Bool) (V : Vertex K (Fin N → K) (Packet K N))
    (h : ∀ x, V.Q x ∈ ambient K extra N) :
    Vertex K (Fin N → K) (ambient K extra N) where
  Q := V.Q.codRestrict (ambient K extra N) h
  L := V.L.comp (ambient K extra N).subtype
  diag := V.diag

/-- The two mutually annihilating symmetric idempotents have rank N
in the indicated ambient space and obey all three selector equations. -/
theorem test_projections {extra : Bool} {u v w : Op K N} (hw : Witness K extra u v w) :
    ∃ V : Fin 2 → Vertex K (Fin N → K) (ambient K extra N),
      (∀ b x, Allowed K extra u v w ((V b).Q x).val) ∧
      (∀ b c, b ≠ c → (V b).P * (V c).P = 0) ∧
      (∀ b, (V b).P * (V b).P = (V b).P) ∧
      (∀ b, Transfer.rk (V b).P = N) ∧
      (∀ b x y, dot K ((V b).P x).val y.val = dot K x.val ((V b).P y).val) := by
  obtain ⟨V,hv,ho,_,hs⟩ := projections K hw
  let R := fun b => restrictVertex K extra (V b) (fun x => allowed_mem K (hv b x))
  refine ⟨R,hv,?_,fun b => (R b).P_id,?_,?_⟩
  · exact fun b c h => Vertex.P_zero (a:=R b) (b:=R c) (ho b c h)
  · intro b
    rw [Transfer.rk_vertex,finrank_pi,Fintype.card_fin]
  · exact fun b x y => hs b x.val y.val

/-- At equality the combined columns of the two test vertices inject,
satisfy the selector equations and have no spare coordinate. -/
def Tight (extra : Bool) (u v w : Op K N) : Prop :=
  ∃ Q : Space K N →ₗ[K] Packet K N, Function.Injective Q ∧
    (∀ x, Allowed K extra u v w (Q x)) ∧ (∀ x, (Q x).2.2.2.2 = 0)

theorem tight_full {extra : Bool} {u v w : Op K N} (h : Tight K extra u v w) :
    FullTest K (rel u) (rel v) (rel w) := by
  obtain ⟨Q,hi,ha,hs⟩ := h
  let X : End K (Space K N) :=
    ⟨⟨fun x => (Q x).1, by intros; simp⟩, by intros; simp⟩
  let Y : End K (Space K N) :=
    ⟨⟨fun x => (Q x).2.1, by intros; simp⟩, by intros; simp⟩
  let Z : End K (Space K N) :=
    ⟨⟨fun x => (Q x).2.2.1, by intros; simp⟩, by intros; simp⟩
  refine ⟨X,Y,Z,?_,fun x => (ha x).1,fun x => (ha x).2.1,fun x => (ha x).2.2.1⟩
  intro x hx hy hz
  have h0 : (Q x).1 = 0 := hx
  have h4 : (Q x).2.2.2.1 = 0 := by rw [(ha x).2.2.2,h0]; simp
  apply hi
  rw [map_zero]
  exact Prod.ext hx (Prod.ext hy (Prod.ext hz (Prod.ext h4 (hs x))))

/-- This covers both equality obstructions, with or without the fourth axis. -/
theorem no_tight_tests (h2 : (2:K) ≠ 0) (hn : 0 < N) (extra : Bool)
    (x y z : Name → Op K N)
    (h : ∀ p ∈ regular, Tight K extra (x p.1) (y p.2.1) (z p.2.2))
    (hs : Tight K extra (x C) (y A) (-z F)) :
    ¬ Tight K extra (x T) (y D) (z E) := by
  letI : Nonempty (Idx N) := ⟨first hn⟩
  exact fun hb => no_full_tests h2 x y z (fun p hp => tight_full K (h p hp))
    (tight_full K hs) (tight_full K hb)

end
end Signed416
end RankGap.Orthogonal
