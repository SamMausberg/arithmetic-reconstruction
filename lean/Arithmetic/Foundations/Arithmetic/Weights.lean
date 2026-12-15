import Lean

/-!
Coefficient recovery in Theorem 1.2 and Section 4.
With q = p - 1 the function step d q multiplies a coefficient sequence by
1 + T^d + ... + T^(q*d). The polynomial is normalized to constant term 1.
All arguments here are independent of the construction of the Hopf filtration.
-/
namespace SmithWeights

def step (d : Nat) : Nat → (Nat → Nat) → Nat → Nat
  | 0, a, n => a n
  | q+1, a, n => a n + if d ≤ n then step d q a (n-d) else 0

def coeff (q : Nat) : List Nat → Nat → Nat
  | [], n => if n = 0 then 1 else 0
  | d :: ds, n => step d q (coeff q ds) n

def ordered (lo : Nat) : List Nat → Prop
  | [] => True
  | d :: ds => lo ≤ d ∧ ordered d ds

theorem step_below {d n : Nat} (hn : n < d) (q : Nat) (a : Nat → Nat) :
    step d q a n = a n := by
  cases q <;> simp [step, Nat.not_le.mpr hn]

theorem constantTerm (q : Nat) {lo : Nat} (hlo : 0 < lo) (ds : List Nat)
    (hs : ordered lo ds) : coeff q ds 0 = 1 := by
  induction ds generalizing lo with
  | nil => simp [coeff]
  | cons d ds ih =>
    obtain ⟨h,hs'⟩ := hs
    have hd : 0 < d := by omega
    rw [coeff, step_below hd]
    exact ih hd hs'

theorem gap {lo n : Nat} (hn : 0 < n) (hlt : n < lo) (q : Nat) (ds : List Nat)
    (hs : ordered lo ds) : coeff q ds n = 0 := by
  induction ds generalizing lo with
  | nil => simp [coeff, Nat.ne_of_gt hn]
  | cons d ds ih =>
    obtain ⟨h,hs'⟩ := hs
    have hd : n < d := by omega
    rw [coeff, step_below hd]
    exact ih hd hs'

theorem leading (q d : Nat) (ds : List Nat) (hd : 0 < d) (hs : ordered d ds) :
    0 < coeff (q+1) (d :: ds) d := by
  rw [coeff, step, if_pos (Nat.le_refl _), Nat.sub_self, step_below hd,
    constantTerm (q+1) hd ds hs]
  omega

theorem step_congr (d q : Nat) {a b : Nat → Nat} (n : Nat)
    (h : ∀ i, i ≤ n → a i = b i) : step d q a n = step d q b n := by
  induction q generalizing n with
  | zero => exact h n (Nat.le_refl n)
  | succ q ih =>
    rw [step, step, h n (Nat.le_refl n), ih (n-d) (fun i hi => h i (by omega))]

theorem cancel_prefix (d q N : Nat) (hd : 0 < d) {a b : Nat → Nat}
    (h : ∀ i, i ≤ N → step d q a i = step d q b i) :
    ∀ i, i ≤ N → a i = b i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    have eq := h n hn
    cases q with
    | zero => exact eq
    | succ q =>
      simp only [step] at eq
      split at eq
      · have rest := step_congr d q (a := a) (b := b) (n-d)
          (fun i hi => ih i (by omega) (by omega))
        omega
      · omega

theorem head_le {q N d e : Nat} {ds es : List Nat} (hd : 0 < d)
    (hs : ordered d ds) (ht : ordered e es)
    (h : ∀ i, i ≤ N → coeff (q+1) (d::ds) i = coeff (q+1) (e::es) i)
    (hle : d ≤ N) : e ≤ d := by
  apply Classical.byContradiction
  intro he
  have a := leading q d ds hd hs
  have b := gap hd (Nat.lt_of_not_le he) (q+1) (e::es) ⟨Nat.le_refl e, ht⟩
  rw [h d hle, b] at a
  omega

theorem short_tail {N d : Nat} (hd : N < d) (ds : List Nat)
    (hs : ordered d ds) (hb : d + ds.sum ≤ 2*N+1) : ds = [] := by
  cases ds with
  | nil => rfl
  | cons e es =>
    have h : d ≤ e := hs.1
    simp only [List.sum_cons] at hb
    omega

/-- If S is the weight sum, only coefficients through floor(S/2) are needed.
    Even the number of factors need not be supplied. -/
theorem recover (q N : Nat) (ds es : List Nat)
    (hs : ordered 1 ds) (ht : ordered 1 es)
    (sum : ds.sum = es.sum) (bound : ds.sum ≤ 2*N + 1)
    (h : ∀ i, i ≤ N → coeff (q+1) ds i = coeff (q+1) es i) : ds = es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es =>
      have he : 1 ≤ e := ht.1
      simp only [List.sum_nil, List.sum_cons] at sum
      omega
  | cons d ds ih =>
    have hd : 1 ≤ d := hs.1
    cases es with
    | nil =>
      simp only [List.sum_nil, List.sum_cons] at sum
      omega
    | cons e es =>
      have he : 1 ≤ e := ht.1
      have hds : ordered d ds := hs.2
      have hes : ordered e es := ht.2
      simp only [List.sum_cons] at sum bound
      have left := head_le hd hds hes h
      have right := head_le he hes hds (fun i hi => (h i hi).symm)
      by_cases small : d ≤ N ∨ e ≤ N
      · have de : d = e := by omega
        subst e
        have lower : ∀ (x : Nat) (xs : List Nat), 1 ≤ x → ordered x xs → ordered 1 xs := by
          intro x xs hx hxs
          cases xs with
          | nil => trivial
          | cons a as => exact ⟨Nat.le_trans hx hxs.1, hxs.2⟩
        have hc := cancel_prefix d (q+1) N hd (a := coeff (q+1) ds)
          (b := coeff (q+1) es) h
        exact congrArg (List.cons d)
          (ih es (lower d ds hd hds) (lower d es hd hes) (by omega) (by omega) hc)
      · have ud := short_tail (N := N) (by omega) ds hds bound
        have ue := short_tail (N := N) (by omega) es hes (by omega)
        subst ds
        subst es
        simp_all

/-- A complete coefficient sequence needs no separate degree input. -/
theorem injective (q : Nat) (ds es : List Nat)
    (hs : ordered 1 ds) (ht : ordered 1 es)
    (h : ∀ i, coeff (q+1) ds i = coeff (q+1) es i) : ds = es := by
  induction ds generalizing es with
  | nil =>
    cases es with
    | nil => rfl
    | cons e es =>
      have he : 0 < e := ht.1
      have pos := leading q e es he ht.2
      rw [← h e] at pos
      simp [coeff, Nat.ne_of_gt he] at pos
  | cons d ds ih =>
    have hd : 0 < d := hs.1
    cases es with
    | nil =>
      have pos := leading q d ds hd hs.2
      rw [h d] at pos
      simp [coeff, Nat.ne_of_gt hd] at pos
    | cons e es =>
      have he : 0 < e := ht.1
      have a := head_le (N := d) (q := q) (ds := ds) (es := es) hd hs.2 ht.2
        (fun i _ => h i) (Nat.le_refl d)
      have b := head_le (N := e) (q := q) (ds := es) (es := ds) he ht.2 hs.2
        (fun i _ => (h i).symm) (Nat.le_refl e)
      have de := Nat.le_antisymm b a
      subst e
      have lower : ∀ (xs : List Nat), ordered d xs → ordered 1 xs := by
        intro xs hxs
        cases xs with
        | nil => trivial
        | cons a as => exact ⟨Nat.le_trans hd hxs.1, hxs.2⟩
      have hc : ∀ i, coeff (q+1) ds i = coeff (q+1) es i := by
        intro i
        exact cancel_prefix d (q+1) i hd (a := coeff (q+1) ds) (b := coeff (q+1) es)
          (fun j _ => h j) i (Nat.le_refl i)
      exact congrArg (List.cons d) (ih es (lower ds hs.2) (lower es ht.2) hc)

/-- The normalized polynomials in Proposition 6.3 differ in degree one
    even though the least weights, cardinalities and sums coincide. -/
theorem same_kernel_lists (q : Nat) :
    [1,1,3].sum = [1,2,2].sum ∧
    coeff (q+1) [1,1,3] 1 = 2 ∧ coeff (q+1) [1,2,2] 1 = 1 := by
  refine ⟨rfl, ?_, ?_⟩ <;>
    simp only [coeff, step, Nat.le_refl, if_true, Nat.sub_self] <;>
    simp [step_below (d := 1) (n := 0) (by decide)]

theorem extremal (c : Nat) (ds : List Nat) (h : ∀ d ∈ ds, c ≤ d) :
    ds.length*c ≤ ds.sum ∧ (ds.sum = ds.length*c ↔ ∀ d ∈ ds, d = c) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    obtain ⟨a,b⟩ := ih (fun x hx => h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul, List.forall_mem_cons, ← b]
    omega

theorem sum_ge_length (ds : List Nat) {lo : Nat} (hl : 1 ≤ lo) (hs : ordered lo ds) :
    ds.length ≤ ds.sum := by
  induction ds generalizing lo with
  | nil => simp
  | cons d ds ih =>
    have hd : lo ≤ d := hs.1
    have h := ih (Nat.le_trans hl hd) hs.2
    simp only [List.length_cons, List.sum_cons]
    omega

theorem two_large (N d a : Nat) (ds : List Nat) (hs : ordered d (a::ds))
    (hb : d + a + ds.sum ≤ ds.length + 2 + 2*N + 1) : d ≤ N+1 := by
  have ha : d ≤ a := hs.1
  by_cases h : a = 0
  · omega
  have := sum_ge_length ds (lo := a) (by omega) hs.2
  omega

/-- Proposition N.2, sufficiency. If b is also given, coefficients through
    floor((S-b)/2) suffice. With fewer than two weights no coefficients are needed. -/
theorem knownCount (q N : Nat) (ds es : List Nat)
    (hs : ordered 1 ds) (ht : ordered 1 es)
    (count : ds.length = es.length) (sum : ds.sum = es.sum)
    (bound : ds.sum ≤ ds.length + 2*N + 1)
    (h : ∀ i, i ≤ N → coeff (q+1) ds i = coeff (q+1) es i) : ds = es := by
  induction ds generalizing es with
  | nil => cases es <;> simp_all
  | cons d ds ih =>
    cases es with
    | nil => simp at count
    | cons e es =>
      have hd : 1 ≤ d := hs.1
      have he : 1 ≤ e := ht.1
      have hds : ordered d ds := hs.2
      have hes : ordered e es := ht.2
      simp only [List.sum_cons, List.length_cons] at sum bound count
      have de : d = e := by
        have left := head_le hd hds hes h
        have right := head_le he hes hds (fun i hi => (h i hi).symm)
        by_cases small : d ≤ N ∨ e ≤ N
        · omega
        cases ds with
        | nil =>
          cases es with
          | nil => simpa using sum
          | cons => simp at count
        | cons a ds =>
          cases es with
          | nil => simp at count
          | cons b es =>
            simp only [List.length_cons, List.sum_cons] at sum bound count
            have l := two_large N d a ds hds (by omega)
            have r := two_large N e b es hes (by omega)
            omega
      subst e
      have lower : ∀ (xs : List Nat), ordered d xs → ordered 1 xs := by
        intro xs hxs
        cases xs with
        | nil => trivial
        | cons a as => exact ⟨Nat.le_trans hd hxs.1, hxs.2⟩
      have hc := cancel_prefix d (q+1) N hd (a := coeff (q+1) ds)
        (b := coeff (q+1) es) h
      exact congrArg (List.cons d)
        (ih es (lower ds hds) (lower es hes) (by omega) (by omega) (by omega) hc)

/-- Indistinguishability below the threshold survives multiplication
    by any common prefix of factors. -/
theorem blind (q N delta : Nat) (prefixList : List Nat) :
    ∀ i, i < N →
      coeff (q+1) (prefixList ++ [N,N+2+delta]) i =
      coeff (q+1) (prefixList ++ [N+1,N+1+delta]) i := by
  induction prefixList with
  | nil =>
    intro i hi
    simp only [List.nil_append, coeff, step_below hi,
      step_below (show i < N+2+delta by omega),
      step_below (show i < N+1 by omega),
      step_below (show i < N+1+delta by omega)]
  | cons d ds ih =>
    intro i hi
    simp only [List.cons_append, coeff]
    exact step_congr d (q+1) i (fun j hj => ih j (by omega))

end SmithWeights
