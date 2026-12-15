import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The exact price of a block of checks

In Lemma 2.1 of *What all the deletions forget*, the scalar check columns
left after a deletion can be partitioned into two bases. We use only the
consequence that two sets of positions cover every other position, and
the check is injective on vectors supported in either set. The two sets
may overlap. The price gap is at least the codimension of each individual
candidate subspace in its block. For the test family the final theorem
improves this to the codimension of their intersection.
-/

namespace BlockPrice16

open Module
variable {F ι H G : Type*} [DivisionRing F]
  [AddCommGroup H] [Module F H] [AddCommGroup G] [Module F G]

/-- The candidate is allowed to choose any subspace separately in each block. -/
def candidate (T : ι → Submodule F H) : Submodule F (ι → H) :=
  Submodule.pi Set.univ T

lemma mem_candidate {T : ι → Submodule F H} {x : ι → H} :
    x ∈ candidate T ↔ ∀ i, x i ∈ T i := by
  simp [candidate, Submodule.mem_pi]

def Separates (C : (ι → H) →ₗ[F] G) (S : Set ι) : Prop :=
  ∀ x : ι → H, (∀ i ∉ S, x i = 0) → C x = 0 → x = 0

def TwoCovers (C : (ι → H) →ₗ[F] G) : Prop :=
  ∀ i, ∃ S U, (∀ j, j = i ∨ j ∈ S ∨ j ∈ U) ∧ Separates C S ∧ Separates C U

section
variable (C : (ι → H) →ₗ[F] G) (T : ι → Submodule F H)

/-- Zero the coordinates outside one set. -/
noncomputable def keep (S : Set ι) :
    candidate T →ₗ[F] candidate T where
  toFun x := ⟨S.indicator x.1, mem_candidate.mpr fun i => by
    by_cases h : i ∈ S
    · simpa [h] using mem_candidate.mp x.2 i
    · simp [h]⟩
  map_add' x y := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ S <;> simp [h]

/-- Both restricted checks land in the same image. -/
noncomputable def check (S : Set ι) :
    candidate T →ₗ[F] (candidate T).map C :=
  ((C.comp (candidate T).subtype).comp (keep T S)).codRestrict _ fun x =>
    ⟨(keep T S x).1, (keep T S x).2, rfl⟩

def entry (i : ι) : candidate T →ₗ[F] T i where
  toFun x := ⟨x.1 i, mem_candidate.mp x.2 i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma vanishes {S : Set ι} (hS : Separates C S)
    (x : candidate T) (h : check C T S x = 0) (j : ι) (hj : j ∈ S) :
    x.1 j = 0 := by
  have h0 : C (S.indicator x.1) = 0 := congrArg Subtype.val h
  have hz := hS (S.indicator x.1) (fun _ hi => Set.indicator_of_notMem hi _) h0
  simpa [hj] using congrFun hz j

lemma injective {S U : Set ι} {i : ι}
    (cover : ∀ j, j = i ∨ j ∈ S ∨ j ∈ U) (hS : Separates C S) (hU : Separates C U) :
    Function.Injective (((check C T S).prod (check C T U)).prod (entry T i)) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x h
  change ((check C T S x, check C T U x), entry T i x) = ((0, 0), 0) at h
  simp only [Prod.mk.injEq] at h
  apply Subtype.ext
  funext j
  rcases cover j with rfl | hj | hj
  · exact congrArg Subtype.val h.2
  · exact vanishes C T hS x h.1.1 j hj
  · exact vanishes C T hU x h.1.2 j hj

end
section
variable [Fintype ι] [FiniteDimensional F H] [FiniteDimensional F G]
  {C : (ι → H) →ₗ[F] G} (T : ι → Submodule F H)

theorem rank_bound (h : TwoCovers C) (i : ι) :
    finrank F (candidate T) ≤
      2 * finrank F ((candidate T).map C) + finrank F (T i) := by
  obtain ⟨S, U, cover, hS, hU⟩ := h i
  have b := LinearMap.finrank_le_finrank_of_injective
    (injective C T cover hS hU)
  rw [finrank_prod, finrank_prod] at b
  simpa only [two_mul] using b

omit [FiniteDimensional F G] in
lemma restricted_nullity (X : Submodule F (ι → H)) :
    finrank F (X.map C) + finrank F ↥(X ⊓ LinearMap.ker C) = finrank F X := by
  have eq := LinearMap.finrank_range_add_finrank_ker (C.domRestrict X)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq, Submodule.map_comap_eq, Submodule.range_subtype] at eq
  exact eq

noncomputable def dist (P Q : Submodule F (ι → H)) : ℕ :=
  finrank F P + finrank F Q - 2 * finrank F ↥(P ⊓ Q)

/-- A stronger inequality than optimality. Any omission costs at least its dimension. -/
theorem price_gap (h : TwoCovers C) (i : ι) :
    finrank F (LinearMap.ker C) ≤ dist (candidate T) (LinearMap.ker C) + finrank F (T i) := by
  have b := rank_bound T h i
  have k := restricted_nullity (C := C) (candidate T)
  unfold dist
  omega

/-- A check with the dimensions of the paper has a unique nearest blockwise
subspace, namely the whole ambient space. -/
theorem price [Nonempty ι] (h : TwoCovers C) {r : ℕ}
    (hk : finrank F (LinearMap.ker C) = (r + 1) * finrank F H)
    (hn : Fintype.card ι = 2 * r + 1) :
    r * finrank F H ≤ dist (candidate T) (LinearMap.ker C) ∧
    (dist (candidate T) (LinearMap.ker C) = r * finrank F H ↔ ∀ i, T i = ⊤) := by
  have bound (i : ι) := price_gap T h i
  rw [Nat.add_mul, one_mul] at hk
  constructor
  · obtain ⟨i⟩ := ‹Nonempty ι›
    have := bound i
    have := (T i).finrank_le
    omega
  constructor
  · intro he i
    apply Submodule.eq_top_of_finrank_eq
    have := bound i
    have := (T i).finrank_le
    omega
  · intro he
    have ht : candidate T = ⊤ := by
      ext x
      simp [mem_candidate, he]
    unfold dist
    rw [ht, top_inf_eq, finrank_top, Module.finrank_pi_fintype]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hn, Nat.add_mul,
      Nat.mul_assoc, one_mul]
    omega

end

/-!
## The check family for every arity

There is one main variable without a copy. Each index `i : α` names one
of the other variables and its copy. The two private columns attached
to an equation are indexed by a Boolean. Rescaling individual columns
and check coordinates gives the signed variants.
-/

namespace Tests

variable {α : Type*}

abbrev Pos (α : Type*) := Option α ⊕ α ⊕ (Bool × Option α)
abbrev main : Pos α := .inl none
abbrev original (i : α) : Pos α := .inl (some i)
abbrev copy (i : α) : Pos α := .inr (.inl i)
abbrev pivot (b : Bool) (i : Option α) : Pos α := .inr (.inr (b, i))

def pair (x : Pos α → H) (i : Option α) : H :=
  x (pivot false i) + x (pivot true i)

variable (F H) in
def matrix : (Pos α → H) →ₗ[F] (Option α ⊕ α → H) where
  toFun x
    | .inl none => x main + pair x none
    | .inl (some i) => x (original i) + pair x none + pair x (some i)
    | .inr i => x (copy i) + pair x (some i)
  map_add' x y := by
    funext j
    have h (i) : pair (x+y) i = pair x i + pair y i := add_add_add_comm _ _ _ _
    rcases j with (_ | i) | i
    · change (x main + y main) + pair (x+y) none =
        (x main + pair x none) + (y main + pair y none)
      rw [h, add_add_add_comm]
    · change ((x (original i) + y (original i)) + pair (x+y) none) + pair (x+y) (some i) =
        (x (original i) + pair x none + pair x (some i)) +
        (y (original i) + pair y none + pair y (some i))
      rw [h, h, add_add_add_comm (x (original i)), add_add_add_comm]
    · change (x (copy i) + y (copy i)) + pair (x+y) (some i) =
        (x (copy i) + pair x (some i)) + (y (copy i) + pair y (some i))
      rw [h, add_add_add_comm]
  map_smul' a x := by
    funext j
    rcases j with (_ | i) | i <;> simp only [RingHom.id_apply, Pi.smul_apply, pair, smul_add]

lemma eliminate (x : Pos α → H) (b : Bool)
    (hp : ∀ j, x (pivot b j) = 0)
    (hv : ∀ i, x (original i) = 0 ∨ x (copy i) = 0)
    (hmain : pair x none = 0) (h : matrix F H x = 0) : x = 0 := by
  have hm : x main + pair x none = 0 := congrFun h (.inl none)
  have hob (i : α) : x (original i) + pair x (some i) = 0 := by
    have h' : x (original i) + pair x none + pair x (some i) = 0 := congrFun h (.inl (some i))
    simpa [hmain] using h'
  have hcp (i : α) : x (copy i) + pair x (some i) = 0 := congrFun h (.inr i)
  have hpairs (j) : pair x j = 0 := by
    cases j with
    | none => exact hmain
    | some i =>
      rcases hv i with ho | hc
      · simpa [ho] using hob i
      · simpa [hc] using hcp i
  funext k
  rcases k with (_ | i) | i | ⟨c, j⟩
  · simpa [hmain] using hm
  · simpa [hpairs] using hob i
  · simpa [hpairs] using hcp i
  · have he := hpairs j
    have hi := hp j
    change x (pivot c j) = 0
    cases b <;> cases c <;> first | exact hi | simpa [pair, hi] using he

/-- Put one of each private pair and one of each original-copy pair in
the first set. If the missing position is an original, give the first set
its copy. The second set receives everything else except the deletion. -/
def first (d : Pos α) (b : Bool) : Set (Pos α)
  | .inl none => False
  | .inl (some i) => d ≠ original i
  | .inr (.inl i) => d = original i
  | .inr (.inr (c, _)) => c ≠ b

def side : Pos α → Bool
  | .inr (.inr (b, _)) => b
  | _ => false

def second (d : Pos α) : Set (Pos α) :=
  {j | j ∉ first d (side d) ∧ j ≠ d}

variable (F H) in
lemma first_separates (d : Pos α) (b : Bool) :
    Separates (matrix F H) (first d b) := by
  intro x empty h
  refine eliminate x b (fun j => empty _ (not_not.mpr rfl)) ?_ ?_ h
  · intro i
    by_cases hi : d = original i
    · exact Or.inl (empty _ (not_not.mpr hi))
    · exact Or.inr (empty _ hi)
  · have hm : x main + pair x none = 0 := congrFun h (.inl none)
    simpa [empty main (not_false)] using hm

variable (F H) in
lemma second_separates (d : Pos α) :
    Separates (matrix F H) (second d) := by
  intro x empty h
  have missed : x d = 0 := empty _ fun hc => hc.2 rfl
  have left (j) (hj : j ∈ first d (side d)) : x j = 0 := empty _ fun hc => hc.1 hj
  have other (j) : x (pivot (!side d) j) = 0 := by
    apply left
    change (!side d) ≠ side d
    cases side d <;> decide
  refine eliminate x (!side d) other ?_ ?_ h
  · intro i
    by_cases hi : d = original i
    · exact Or.inr (left _ hi)
    · exact Or.inl (left _ hi)
  · have hm : x main + pair x none = 0 := congrFun h (.inl none)
    have ho (i : α) : x (original i) + pair x none + pair x (some i) = 0 :=
      congrFun h (.inl (some i))
    have hc (i : α) : x (copy i) + pair x (some i) = 0 := congrFun h (.inr i)
    rcases d with (_ | i) | i | ⟨b, j⟩
    · simpa [main, missed] using hm
    · have hy := left (copy i) rfl
      have hp : pair x (some i) = 0 := by simpa [hy] using hc i
      simpa [original, hp, missed] using ho i
    · have hx := left (original i) (by change copy i ≠ original i; simp [copy, original])
      have hp : pair x (some i) = 0 := by simpa [copy, missed] using hc i
      simpa [hx, hp] using ho i
    · have hp : pair x j = 0 := by
        change x (pivot b j) = 0 at missed
        have ht : x (pivot (!b) j) = 0 := other j
        cases b <;> simp_all only [pair, Bool.not_false, Bool.not_true, add_zero]
      cases j with
      | none => exact hp
      | some i =>
        have hx := left (original i)
          (by change pivot b (some i) ≠ original i; simp [pivot, original])
        simpa [hx, hp] using ho i

variable (F H α) in
theorem covers : TwoCovers (matrix (α := α) F H) := by
  intro d
  refine ⟨first d (side d), second d, ?_, first_separates F H _ _, second_separates F H d⟩
  intro j
  by_cases hd : j = d
  · exact Or.inl hd
  by_cases h : j ∈ first d (side d)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, hd⟩)

variable (F H α) in
lemma onto : Function.Surjective (matrix (α := α) F H) := by
  intro y
  let x : Pos α → H
    | .inl i => y (.inl i)
    | .inr (.inl i) => y (.inr i)
    | .inr (.inr _) => 0
  refine ⟨x, ?_⟩
  funext j
  rcases j with (_ | i) | i <;>
    simp [matrix, x, main, original, copy, pair, pivot]

variable [Fintype α] [FiniteDimensional F H]

lemma card : Fintype.card (Pos α) = 2 * (2 * Fintype.card α + 1) + 1 := by
  simp [Pos]
  omega

variable (F H α) in
lemma nullity :
    finrank F (LinearMap.ker (matrix (α := α) F H)) =
      (2 * Fintype.card α + 1 + 1) * finrank F H := by
  have eq := LinearMap.finrank_range_add_finrank_ker (matrix (α := α) F H)
  rw [LinearMap.range_eq_top.mpr (onto F H α), finrank_top,
    finrank_pi_fintype F, finrank_pi_fintype F] at eq
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sum, Fintype.card_option, Nat.add_mul, Nat.mul_assoc, one_mul] at eq ⊢
  omega

/-- Uniform in the number of original variables and the size of each block. -/
theorem exact_price (D : Pos α → Submodule F H) :
    (2 * Fintype.card α + 1) * finrank F H ≤
      dist (candidate D) (LinearMap.ker (matrix F H)) ∧
    (dist (candidate D) (LinearMap.ker (matrix F H)) =
      (2 * Fintype.card α + 1) * finrank F H ↔ ∀ i, D i = ⊤) :=
  price D (covers F H α) (nullity F H α) card

end Tests
end BlockPrice16

/-!
## A sharper bound for the whole intersection

On two copies of each block use three linear operations, zero, identity
and a rotation. Every pairwise difference of distinct operations is
invertible. On the common kernel of the original and rotated checks,
the two entries at one position determine both entries at every other
position by changes of coordinates preserving every subspace. Thus
the stacked kernel embeds in two copies of the common intersection.
-/
namespace BlockPrice16.Tests
open Module
variable {F H α : Type*} [DivisionRing F] [AddCommGroup H] [Module F H]

/-- Both this map and its difference from the identity are invertible
over any coefficient ring. -/
def turn (v : H × H) : H × H := (-v.2, v.1 + v.2)

lemma turn_inv (v : H × H) : turn (v - turn v) = v ∧ turn v - turn (turn v) = v := by
  constructor <;> ext <;> simp [turn]

lemma turn_inj : Function.Injective (turn (H := H)) := by
  intro x y h
  rw [← (turn_inv x).2, ← (turn_inv y).2, h]

def twist (x : Pos α → H × H) : Pos α → H × H
  | .inl none => turn (x main)
  | .inl (some _) => 0
  | .inr (.inl i) => x (copy i)
  | .inr (.inr (false, _)) => 0
  | .inr (.inr (true, none)) => x (pivot true none)
  | .inr (.inr (true, some i)) => turn (x (pivot true (some i)))

def solved (a : H × H) : Pos α → H × H
  | .inl none => a
  | .inl (some _) => a - turn a
  | .inr (.inl _) => -turn a
  | .inr (.inr (false, _)) => turn a - a
  | .inr (.inr (true, none)) => -turn a
  | .inr (.inr (true, some _)) => a

/-- Solving the two stacked checks gives a single pair of free vectors. -/
lemma solve (x : Pos α → H × H) (h : matrix F (H × H) x = 0)
    (ht : matrix F (H × H) (twist x) = 0) : x = solved (x main) := by
  have a0 : x main + pair x none = 0 := congrFun h (.inl none)
  have b0 : turn (x main) + (0 + x (pivot true none)) = 0 := congrFun ht (.inl none)
  rw [zero_add] at b0
  have q0 := eq_neg_of_add_eq_zero_right b0
  have p0 : x (pivot false none) = turn (x main) - x main := by
    have h' := eq_neg_of_add_eq_zero_right a0
    unfold pair at h'
    rw [q0] at h'
    rw [eq_sub_of_add_eq h']
    simp [sub_eq_add_neg, add_comm]
  have q (i : α) : x (pivot true (some i)) = x main := by
    have h' : 0 + (0 + x (pivot true none)) +
        (0 + turn (x (pivot true (some i)))) = 0 := congrFun ht (.inl (some i))
    simp only [zero_add, q0, neg_add_eq_zero] at h'
    exact turn_inj h'.symm
  have cp (i : α) : x (copy i) = -turn (x main) := by
    have h' : x (copy i) + (0 + turn (x (pivot true (some i)))) = 0 := congrFun ht (.inr i)
    rw [zero_add, q] at h'
    exact eq_neg_of_add_eq_zero_left h'
  have p (i : α) : x (pivot false (some i)) = turn (x main) - x main := by
    have h' : x (copy i) + (x (pivot false (some i)) + x (pivot true (some i))) = 0 :=
      congrFun h (.inr i)
    rw [cp, q, neg_add_eq_zero] at h'
    exact eq_sub_of_add_eq h'.symm
  have orig (i : α) : x (original i) = x main - turn (x main) := by
    have h' : x (original i) + pair x none + pair x (some i) = 0 :=
      congrFun h (.inl (some i))
    rw [eq_neg_of_add_eq_zero_right a0] at h'
    simp only [pair, p, q, sub_add_cancel, add_assoc] at h'
    rw [eq_neg_of_add_eq_zero_left h']
    simp [sub_eq_add_neg, add_comm]
  funext j
  rcases j with (_ | i) | i | ⟨b, j⟩
  · rfl
  · exact orig i
  · exact cp i
  · cases b
    · cases j with
      | none => exact p0
      | some i => exact p i
    · cases j with
      | none => exact q0
      | some i => exact q i

def good (S : Submodule F H) (v : H × H) : Prop := v.1 ∈ S ∧ v.2 ∈ S

lemma good_rot {S : Submodule F H} {v : H × H} (hv : good S v) : good S (turn v) :=
  ⟨S.neg_mem hv.2, S.add_mem hv.1 hv.2⟩

lemma good_sub {S : Submodule F H} {v w : H × H} (hv : good S v) (hw : good S w) :
    good S (v-w) := ⟨S.sub_mem hv.1 hw.1, S.sub_mem hv.2 hw.2⟩

lemma good_neg {S : Submodule F H} {v : H × H} (hv : good S v) :
    good S (-v) := ⟨S.neg_mem hv.1, S.neg_mem hv.2⟩

lemma recover {S : Submodule F H} (v : H × H) (j : Pos α) (h : good S (solved v j)) :
    good S v := by
  have hr (ht : good S (-turn v)) : good S v := by
    have hh : good S (turn v) := by simpa using good_neg ht
    simpa only [(turn_inv v).2] using good_sub hh (good_rot hh)
  have hs (ht : good S (turn v - v)) : good S v := by
    have hh : good S (v - turn v) := by simpa using good_neg ht
    simpa only [(turn_inv v).1] using good_rot hh
  rcases j with (_ | i) | i | ⟨b, j⟩
  · exact h
  · change good S (v - turn v) at h
    simpa only [(turn_inv v).1] using good_rot h
  · exact hr h
  · cases b
    · exact hs h
    · cases j
      · exact hr h
      · exact h

variable (T : Pos α → Submodule F H)
abbrev PairDomain := candidate T × candidate T
def pack (x : PairDomain T) (j : Pos α) : H × H := (x.1.1 j, x.2.1 j)

lemma pack_good (x : PairDomain T) (j : Pos α) : good (T j) (pack T x j) :=
  ⟨mem_candidate.mp x.1.2 j, mem_candidate.mp x.2.2 j⟩

lemma twist_good (x : PairDomain T) (j : Pos α) : good (T j) (twist (pack T x) j) := by
  have hx := pack_good T x j
  rcases j with (_ | i) | i | ⟨b, j⟩
  · exact good_rot hx
  · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
  · exact hx
  · cases b
    · exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · cases j
      · exact hx
      · exact good_rot hx

lemma twist_add (x y : PairDomain T) (j : Pos α) :
    twist (pack T (x+y)) j = twist (pack T x) j + twist (pack T y) j := by
  have hp (i) : pack T (x+y) i = pack T x i + pack T y i := rfl
  have hr (u v : H × H) : turn (u+v) = turn u + turn v := by
    ext <;> simp [turn, add_add_add_comm, add_comm]
  rcases j with (_ | i) | i | ⟨(_ | _), (_ | i)⟩ <;> simp [twist, hp, hr]

lemma twist_smul (a : F) (x : PairDomain T) (j : Pos α) :
    twist (pack T (a • x)) j = a • twist (pack T x) j := by
  have hp (i) : pack T (a • x) i = a • pack T x i := rfl
  have hr (u : H × H) : turn (a • u) = a • turn u := by
    ext <;> simp [turn, smul_add]
  rcases j with (_ | i) | i | ⟨(_ | _), (_ | i)⟩ <;> simp [twist, hp, hr]

def twistPair : PairDomain T →ₗ[F] PairDomain T where
  toFun x :=
    (⟨fun j => (twist (pack T x) j).1, mem_candidate.mpr fun j => (twist_good T x j).1⟩,
     ⟨fun j => (twist (pack T x) j).2, mem_candidate.mpr fun j => (twist_good T x j).2⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext <;> funext j
    · exact congrArg Prod.fst (twist_add T x y j)
    · exact congrArg Prod.snd (twist_add T x y j)
  map_smul' a x := by
    apply Prod.ext <;> apply Subtype.ext <;> funext j
    · exact congrArg Prod.fst (twist_smul T a x j)
    · exact congrArg Prod.snd (twist_smul T a x j)

noncomputable def restricted :
    candidate T →ₗ[F] (candidate T).map (matrix F H) :=
  ((matrix F H).domRestrict (candidate T)).codRestrict _ fun x =>
    ⟨x.1, x.2, rfl⟩

noncomputable def joined := (restricted T).prodMap (restricted T)
noncomputable def stacked := (joined T).prod ((joined T).comp (twistPair T))

lemma pair_vanishes (x : PairDomain T) (h : joined T x = 0) :
    matrix F (H × H) (pack T x) = 0 := by
  have h₁ : matrix F H x.1.1 = 0 := congrArg (fun z => z.1.val) h
  have h₂ : matrix F H x.2.1 = 0 := congrArg (fun z => z.2.val) h
  funext j
  apply Prod.ext
  · rcases j with (_ | i) | i
    · exact congrFun h₁ (.inl none)
    · exact congrFun h₁ (.inl (some i))
    · exact congrFun h₁ (.inr i)
  · rcases j with (_ | i) | i
    · exact congrFun h₂ (.inl none)
    · exact congrFun h₂ (.inl (some i))
    · exact congrFun h₂ (.inr i)

noncomputable abbrev Null := LinearMap.ker (stacked T)
lemma solved_null (x : Null T) : pack T x.1 = solved (pack T x.1 main) := by
  have h : stacked T x.1 = 0 := x.2
  have hf : joined T x.1 = 0 := congrArg Prod.fst h
  have hs : joined T (twistPair T x.1) = 0 := congrArg Prod.snd h
  exact solve _ (pair_vanishes T x.1 hf) (pair_vanishes T _ hs)

abbrev Common : Submodule F H := ⨅ i, T i

lemma common_null (x : Null T) : good (Common T) (pack T x.1 main) := by
  have h (i) : good (T i) (pack T x.1 main) := by
    apply recover _ i
    rw [← solved_null T x]
    exact pack_good T x.1 i
  exact ⟨(Submodule.mem_iInf T).mpr fun i => (h i).1, (Submodule.mem_iInf T).mpr fun i => (h i).2⟩

def readMain : Null T →ₗ[F] (Common T × Common T) where
  toFun x := (⟨(pack T x.1 main).1, (common_null T x).1⟩,
              ⟨(pack T x.1 main).2, (common_null T x).2⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma readMain_injective : Function.Injective (readMain T) := by
  intro x y h
  have h0 : pack T x.1 main = pack T y.1 main :=
    congrArg (fun z => (z.1.val, z.2.val)) h
  have hc := (solved_null T x).trans ((congrArg solved h0).trans (solved_null T y).symm)
  apply Subtype.ext
  apply Prod.ext <;> apply Subtype.ext <;> funext j
  · exact congrArg Prod.fst (congrFun hc j)
  · exact congrArg Prod.snd (congrFun hc j)

variable [Fintype α] [FiniteDimensional F H]

/-- The rank deficiency detects the whole intersection simultaneously.
This proof uses neither indeterminates nor a field extension. -/
theorem common_defect :
    finrank F (candidate T) ≤ 2 * finrank F ((candidate T).map (matrix F H)) +
      finrank F (Common T) := by
  have k := LinearMap.finrank_le_finrank_of_injective (readMain_injective T)
  have r := LinearMap.finrank_range_add_finrank_ker (stacked T)
  have s := (LinearMap.range (stacked T)).finrank_le
  unfold Null at k
  simp only [finrank_prod] at k r s
  omega

theorem intersection_gap :
    (2 * Fintype.card α + 1) * finrank F H + finrank F H ≤
      dist (candidate T) (LinearMap.ker (matrix F H)) + finrank F (Common T) := by
  have b := common_defect T
  have h := nullity F H α
  rw [Nat.add_mul, one_mul] at h
  have k := restricted_nullity (C := matrix F H) (candidate T)
  unfold dist
  omega

end BlockPrice16.Tests
