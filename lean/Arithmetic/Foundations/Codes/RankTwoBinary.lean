import Arithmetic.Foundations.Codes.RankTwoCircuits

/-!
# Binary arithmetic using a triangle

Over the two-element field, three distinct nonzero rows can be made to
avoid three prescribed colours if and only if the colours are not all
equal. This gives a direct circuit reduction with no appeal to a
complexity classification of graph colouring.
-/

namespace RankTwoBinary

open RankTwoCompletion RankTwoCircuits RankTwoGates

abbrev F := ZMod 2
abbrev V := Vec F

variable {A : Type}

def nae (x y z : F) : Prop := ¬ (x = y ∧ y = z)

private theorem bit : ∀ t : F, t = 0 ∨ t = 1 := by decide

private theorem selection (x y z : F) :
    nae x y z ↔ ∃ a b c : V, dot a (x,1) = 1 ∧ dot b (y,1) = 1 ∧ dot c (z,1) = 1 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  unfold nae
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;>
    rcases bit z with rfl | rfl <;> decide

def triangle (i j : Fin 3) : Option F := some (if i = j then 0 else 1)

def links (a b c : A) : Fin 3 → Option (A × F) :=
  ![some (a,1), some (b,1), some (c,1)]

/-- A triangle of three rows and three columns with prescribed diagonal
zero and off-diagonal one. Each row also tests one scalar column. -/
theorem not_all_equal (a b c : A) :
    Expressible 6 (fun v : A → F => nae (v a) (v b) (v c)) := by
  refine ⟨Fin 3, Fin 3, inferInstance, inferInstance, fun _ => (none,none), fun _ => (none,none),
    triangle, links a b c, by simp, fun _ => ⟨blank,blank⟩, fun _ => ⟨blank,blank⟩,
    ?_, ?_, ?_⟩
  · intro i j
    unfold triangle
    split <;> simp
  · simp [Fin.forall_fin_succ, links]
  · intro v
    simp only [selection]
    constructor
    · rintro ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩
      let u := ![x,y,z]
      have ht (i : Fin 3) : link v (u i) (links a b c i) := by
        fin_cases i
        · exact hx
        · exact hy
        · exact hz
      have hn (i : Fin 3) : u i ≠ 0 := by
        have h : dot (u i) (![v a,v b,v c] i, 1) = 1 := by
          fin_cases i
          · exact hx
          · exact hy
          · exact hz
        intro he
        simp [he, dot] at h
      have hd (i j : Fin 3) (h : i ≠ j) : u i ≠ u j := by
        fin_cases i <;> fin_cases j <;> simp_all [u, ne_comm]
      refine ⟨u, fun i => RankTwoGates.Binary.cross (u i),
        fun i => ⟨⟨fits_none _, fits_none _⟩, ht i⟩,
        fun _ => ⟨fits_none _, fits_none _⟩, ?_⟩
      intro i j
      apply (fits_some _ _).mpr
      by_cases he : i = j
      · subst j
        rw [if_pos rfl]
        exact RankTwoGates.Binary.table.1 _
      · rw [if_neg he]
        exact RankTwoGates.Binary.table.2 _ _ (hn i) (hn j) (hd i j he)
    · rintro ⟨u,w,hu,_,ht⟩
      have hd (i j : Fin 3) (h : i ≠ j) : u i ≠ u j := by
        have h₁ : dot (u i) (w j) = 1 := by simpa [triangle, h] using ht i j
        have h₀ : dot (u j) (w j) = 0 := by simpa [triangle] using ht j j
        intro he
        rw [he, h₀] at h₁
        exact zero_ne_one h₁
      exact ⟨u 0,u 1,u 2,(hu 0).2,(hu 1).2,(hu 2).2,
        hd 0 1 (by decide), hd 0 2 (by decide), hd 1 2 (by decide)⟩

def nand (x y z : F) := z = 1 + x*y

/-- To require z = NAND(x,y), exclude x = z = 0, y = z = 0 and
x = y = z = 1. The last exclusion uses two complementary bits. -/
private lemma nand_table (x y z : F) :
    nand x y z ↔ ∃ t u : F, nae x z 0 ∧ nae y z 0 ∧
      nae x y t ∧ nae t t u ∧ nae u z 1 := by
  unfold nand nae
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;>
    rcases bit z with rfl | rfl <;> decide

theorem nand_gate (a b c : A) :
    Expressible 36 (fun v : A → F => nand (v a) (v b) (v c)) := by
  have h : (fun v : A → F => nand (v a) (v b) (v c)) =
      (fun v => ∃ o i t u : F, o = 0 ∧ i = 1 ∧ nae (v a) (v c) o ∧ nae (v b) (v c) o ∧
        nae (v a) (v b) t ∧ nae t t u ∧ nae u (v c) i) := by
    funext v
    simp only [nand_table]
    apply propext
    constructor
    · rintro ⟨t,u,h⟩
      exact ⟨0,1,t,u,rfl,rfl,h⟩
    · rintro ⟨_,_,t,u,rfl,rfl,h⟩
      exact ⟨t,u,h⟩
  rw [h]
  refine' Expressible.weaken ?_ ?_
  rotate_left
  · repeat' apply Expressible.bind
    repeat' first | apply Expressible.and | apply not_all_equal | apply Expressible.const |
      exact zero_bit | exact one_bit
  · decide

private lemma product_table (x y z : F) :
    z = x*y ↔ ∃ t : F, nand x y t ∧ nae t t z := by
  unfold nand nae
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;>
    rcases bit z with rfl | rfl <;> decide

private lemma sum_table (x y z : F) :
    z = x+y ↔ ∃ t u w : F, nand x y t ∧ nand x t u ∧ nand y t w ∧ nand u w z := by
  unfold nand
  rcases bit x with rfl | rfl <;> rcases bit y with rfl | rfl <;>
    rcases bit z with rfl | rfl <;> decide

theorem product (a b c : A) :
    Expressible 43 (fun v : A → F => v c = v a * v b) := by
  simp only [product_table]
  refine' Expressible.weaken ?_ ?_
  rotate_left
  · apply Expressible.bind
    apply Expressible.and
    · apply nand_gate
    · apply not_all_equal
  · decide

theorem sum (a b c : A) :
    Expressible 147 (fun v : A → F => v c = v a + v b) := by
  simp only [sum_table]
  refine' Expressible.weaken ?_ ?_
  rotate_left
  · repeat' apply Expressible.bind
    repeat' first | apply Expressible.and | apply nand_gate
  · decide

theorem gate (g : Gate A) :
    Expressible 147 (fun x : A → F => equation x g) := by
  cases g with
  | add a b z => exact sum a b z
  | mul a b z => exact (product a b z).weaken (by decide)

theorem all_gates (G : Finset (Gate A)) :
    Expressible (147 * G.card) (fun x : A → F => ∀ g ∈ G, equation x g) := by
  classical
  induction G using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, false_implies, implies_true, Finset.card_empty, mul_zero]
    exact Expressible.trivial
  | insert g G hnot ih =>
    simp only [Finset.forall_mem_insert]
    exact ((gate g).and ih).weaken (by rw [Finset.card_insert_of_notMem hnot]; omega)

/-- A finite binary arithmetic circuit has a single partial matrix for
all pinnings. Each gate adds at most 147 local rows and columns in total. -/
theorem circuit [Fintype A] (G : Finset (Gate A)) :
    Represented (147 * G.card) (fun x : A → F => ∀ g ∈ G, equation x g) :=
  (all_gates G).matrix

section Transport

variable {K : Type} [Field K] (e : F ≃+* K)

private def move (u : Vec F) : Vec K := (e u.1, e u.2)
private def back (u : Vec K) : Vec F := (e.symm u.1, e.symm u.2)

private def movePin (p : Vec (Option F)) : Vec (Option K) := (p.1.map e, p.2.map e)

private lemma inverse (u : Vec F) : back e (move e u) = u := by
  simp [back, move]

private lemma binary_map (p : Option F) (h : binary p) : binary (p.map e) := by
  rcases p with _ | x
  · exact blank
  rcases h x rfl with rfl | rfl <;> simp

private lemma fits_map (p : Option F) (x : K) :
    fits (p.map e) x ↔ fits p (e.symm x) := by
  rcases p with _ | t
  · simp
  · simp [RingEquiv.symm_apply_eq]

private lemma agrees_map (p : Vec (Option F)) (u : Vec K) :
    agrees (movePin e p) u ↔ agrees p (back e u) :=
  and_congr (fits_map e _ _) (fits_map e _ _)

private lemma test_map (p : Option F) (u v : Vec K) :
    fits (p.map e) (dot u v) ↔ fits p (dot (back e u) (back e v)) := by
  rw [fits_map]
  simp [dot, back]

private lemma link_map (x : A → K) (u : Vec K) (l : Option (A × F)) :
    link x u (l.map (fun p => (p.1, e p.2))) ↔ link (e.symm ∘ x) (back e u) l := by
  rcases l with _ | ⟨a,t⟩
  · exact Iff.rfl
  · change dot u (x a, 1) = e t ↔ dot (back e u) (e.symm (x a),1) = t
    rw [← RingEquiv.symm_apply_eq e]
    simp [dot, back]

include e in
private lemma transport {n : ℕ} {G : Finset (Gate A)}
    (h : Expressible n (fun x : A → F => ∀ g ∈ G, equation x g)) :
    Expressible n (fun x : A → K => ∀ g ∈ G, equation x g) := by
  obtain ⟨R,C,r,c,U,V,T,W,hs,hu,hv,ht,hw,hp⟩ := h
  let W' := fun i => (W i).map (fun p => (p.1, e p.2))
  refine ⟨R,C,r,c,movePin e ∘ U,movePin e ∘ V,fun i j => (T i j).map e,W',hs,
    fun i => ⟨binary_map e _ (hu i).1, binary_map e _ (hu i).2⟩,
    fun j => ⟨binary_map e _ (hv j).1, binary_map e _ (hv j).2⟩,
    fun i j => binary_map e _ (ht i j), ?_, ?_⟩
  · intro i
    have h' := binary_map e _ (hw i)
    simpa [W', Function.comp_def] using h'
  · intro x
    have he (g : Gate A) : equation x g ↔ equation (e.symm ∘ x) g := by
      cases g <;> simp only [equation, Function.comp_apply, ← map_add, ← map_mul,
        EmbeddingLike.apply_eq_iff_eq]
    simp only [he]
    constructor
    · intro hx
      obtain ⟨u,w,h₁,h₂,h₃⟩ := (hp _).mp hx
      refine ⟨move e ∘ u, move e ∘ w, fun i => ⟨(agrees_map e _ _).mpr ?_,
        (link_map e x _ _).mpr ?_⟩, fun j => (agrees_map e _ _).mpr ?_,
        fun i j => (test_map e _ _ _).mpr ?_⟩
      · simpa only [Function.comp_apply, inverse] using (h₁ i).1
      · simpa only [Function.comp_apply, inverse] using (h₁ i).2
      · simpa only [Function.comp_apply, inverse] using h₂ j
      · simpa only [Function.comp_apply, inverse] using h₃ i j
    · rintro ⟨u,w,h₁,h₂,h₃⟩
      exact (hp _).mpr ⟨back e ∘ u,back e ∘ w,fun i => ⟨(agrees_map e _ _).mp (h₁ i).1,
        (link_map e x _ _).mp (h₁ i).2⟩,fun j => (agrees_map e _ _).mp (h₂ j),
        fun i j => (test_map e _ _ _).mp (h₃ i j)⟩

end Transport

/-- For each field, every finite set of arithmetic gates has a single
ordinary rank-two completion pattern with at most 147 auxiliary rows
and columns per gate. Only the wire columns depend on the input pins. -/
theorem any_field {K : Type} [Field K] [Fintype A] (G : Finset (Gate A)) :
    Represented (147 * G.card) (fun x : A → K => ∀ g ∈ G, equation x g) := by
  classical
  apply Expressible.matrix
  by_cases h : ∃ t : K, t ≠ 0 ∧ t ≠ 1
  · exact (Expressible.all_gates h G).weaken (Nat.mul_le_mul_right _ (by decide))
  push_neg at h
  let e : Bool ≃ K :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun x => decide (x ≠ 0)
      left_inv := by intro b; cases b <;> simp
      right_inv := by
        intro x
        by_cases hx : x = 0
        · simp [hx]
        · simp [h x hx] }
  letI := Fintype.ofEquiv Bool e
  have hc : Fintype.card K = 2 := (Fintype.card_congr e).symm.trans (by decide)
  exact transport (ZMod.ringEquivOfPrime K Nat.prime_two hc) (all_gates G)

end RankTwoBinary
