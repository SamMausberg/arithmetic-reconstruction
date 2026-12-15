import Arithmetic.Readers.StorageLPBank

/-!
The canonical fixed-address LP with one variable for each nonempty
set of users, and a dummy variable fixed at zero for the empty set.
-/
noncomputable section
open scoped Classical
namespace ExactStorage

variable {K V C I : Type*} [Field K] [AddCommGroup V] [Module K V]
variable [Fintype I] [Fintype C]

def colKernel (A : I → Submodule K V) (T : Finset I) :=
  T.sup A

/-- The demands and rank constraints of (2.7) with precisely the
canonical column types. -/
structure TypeLP (A : I → Submodule K V) (w : Finset I → ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ w t
  empty : w ∅ = 0
  demand : ∀ i, lpWeight w (fun t => i ∈ t) = dimV K V - rd (A i)
  ranks : ∀ i, lpSublists w (fun t => i ∈ t) (colKernel A)

lemma TypeLP.row [FiniteDimensional K V] {A : I → Submodule K V} {w : Finset I → ℝ}
    (h : TypeLP A w) (i : I) :
    LPRow w (fun t => i ∈ t) (colKernel A) (A i) :=
  ⟨fun _ hit => Finset.le_sup hit,h.demand i,
    (lpQuota_iff h.nonneg (h.demand i)).mpr (h.ranks i)⟩

def aggregate (w : C → ℝ) (T : C → Finset I) (t : Finset I) :=
  ∑ c, if T c = t ∧ t ≠ ∅ then w c else 0

omit [Fintype I] in
lemma aggregate_nonneg {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (T : C → Finset I)
    (t : Finset I) : 0 ≤ aggregate w T t := by
  apply Finset.sum_nonneg
  intro c _
  split
  · exact hw _
  · exact le_rfl

lemma aggregate_sum {w : C → ℝ} (hw : ∀ c, 0 ≤ w c) (T : C → Finset I) :
    (∑ t, aggregate w T t) ≤ ∑ c, w c := by
  unfold aggregate
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro c _
  have e : (∑ t, if T c = t ∧ t ≠ ∅ then w c else 0) =
      if T c ≠ ∅ then w c else 0 := by
    rw [Finset.sum_eq_single (T c)]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb h.1.symm)
    · simp
  rw [e]
  split
  · exact le_rfl
  · exact hw _

lemma aggregate_weight (w : C → ℝ) (T : C → Finset I)
    (P : Finset I → Prop) (h : ¬P ∅) :
    lpWeight (aggregate w T) P = lpWeight w (fun c => P (T c)) := by
  unfold lpWeight aggregate
  rw [show (∑ t, if P t then ∑ c, if T c = t ∧ t ≠ ∅ then w c else 0 else 0) =
      ∑ t, ∑ c, if P t then if T c = t ∧ t ≠ ∅ then w c else 0 else 0 from by
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : P t <;> simp [ht]]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single (T c)]
  · by_cases e : T c = ∅
    · simp [e,h]
    · simp [e]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma aggregate_row {A : I → Submodule K V} {w : C → ℝ} {U : I → C → Prop}
    {X : C → Submodule K V} (hw : ∀ c, 0 ≤ w c) (rows : ∀ i, LPRow w (U i) X (A i))
    {T : C → Finset I} (types : ∀ i c, i ∈ T c ↔ U i c) (i : I) :
    LPRow (aggregate w T) (fun t => i ∈ t) (colKernel A) (A i) := by
  have bound (c : C) : colKernel A (T c) ≤ X c :=
    Finset.sup_le (fun j hj => (rows j).included c ((types j c).mp hj))
  have h := (rows i).refine hw
    (Y:=fun c => colKernel A (T c))
    (fun c hc => Finset.le_sup ((types i c).mpr hc)) bound
  refine ⟨fun _ hi => Finset.le_sup hi,?_,?_⟩
  · rw [aggregate_weight _ _ _ (by simp)]
    simp only [types,h.demand]
  · intro G
    rw [aggregate_weight _ _ _ (by simp [lpNeed])]
    simpa only [lpNeed,types] using h.quota G

theorem grouped_lp [FiniteDimensional K V]
    {A : I → Submodule K V} {w : C → ℝ} {U : I → C → Prop}
    {X : C → Submodule K V} (hw : ∀ c, 0 ≤ w c) (rows : ∀ i, LPRow w (U i) X (A i)) :
    ∃ z : Finset I → ℝ, TypeLP A z ∧ (∑ t, z t) ≤ ∑ c, w c := by
  let T : C → Finset I := fun c => Finset.univ.filter (fun i => U i c)
  have h := aggregate_row hw rows (T:=T) (by simp [T])
  have hp := aggregate_nonneg hw T
  exact ⟨aggregate w T,⟨hp,by simp [aggregate],fun i => (h i).demand,
    fun i => (lpQuota_iff hp (h i).demand).mp (h i).quota⟩, aggregate_sum hw T⟩

theorem lp_of_bank [FiniteDimensional K V] {N : ℕ} (n : 0 < N)
    {A : I → Submodule K V} {S : Bank K (Fin N → V)}
    (h : ∀ i, Detect S ⊤ (block N (A i))) :
    ∃ z : Finset I → ℝ, TypeLP A z ∧ (∑ t, z t) ≤ (S.card : ℝ) / N := by
  choose U hu using fun i => (h i).lpRow
  have cert := grouped_lp (fun _ => by positivity) (fun i => (hu i).contract n)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,
    ←mul_div_assoc,mul_one] using cert

end ExactStorage
end
