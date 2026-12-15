import Arithmetic.Rank.Decidability.RankStrictGrowth
import Arithmetic.Rank.Rational.KneserTransfer
import Mathlib.Data.List.Sublists

/-!
# Attainment at a prescribed rational slope above two

Compile the overlapping Kneser construction on finite graph codes. A vertex
can occur in several bags. Filtering a common list of tokens gives the same
name in every bag, so that the compiler identifies precisely these copies.

The same compiler applies to all numerator and denominator inputs.
On the promise of the value, the existence of a finite ratio at most
that value is recursively enumerable. The reduction from halting even
ensures error at most one on the specified multiples of the denominator.
-/

universe u
namespace RankUniversal.Graphs.Strict.Rational
open RankGap.Graph922 RankGap.Profiles Primrec
noncomputable section

namespace Code

variable {β : Type*} [Primcodable β]

theorem subsets_prim : Primrec (@List.sublists' β) := by
  have h := list_foldr (h := fun _ z => z.2 ++ z.2.map (List.cons z.1))
    (Primrec.id (α := List β)) (const [[]]) (Primrec₂.mk (list_append.comp
      (snd.comp snd) (list_map (snd.comp snd)
        (Primrec₂.mk (list_cons.comp (fst.comp (snd.comp fst)) snd)))))
  apply h.of_eq
  intro l
  simp only [id_eq]
  induction l with
  | nil => rfl
  | cons y ys ih => simp only [List.foldr_cons, List.sublists'_cons, ih]

abbrev Key := ℕ × ℕ × ℕ
abbrev Label := List Key
abbrev Blocks := List (List Label)

/-- The four tags distinguish common, original, spare and private tokens.
Each ordered nonedge contributes a triple, including the diagonal cases. -/
def triple (f : ℕ) (p : ℕ × ℕ) : Label :=
  (1,p.1,0) :: (if p.1 = p.2 then (2,p.1,0) else (1,p.2,0)) ::
    (3,p.1,p.2) :: (List.range f).map (fun i => (0,i,0))

def contexts (f : ℕ) (s : GraphInput) : List Label :=
  ((Front.pairs s.1 s.1).filter fun p => !(edge s p.1 p.2)).map (triple f)

def restrictTo (R A : Label) : Label := R.filter fun x => decide (x ∈ A)

/-- Enumerate the m-subsets inside this bag, giving each the order
and multiplicities induced by the same global token list R. -/
def choices (m : ℕ) (R A : Label) : List Label :=
  (A.dedup.sublists'.filter fun C => decide (C.length = m)).map (restrictTo R)

def blocks (f m : ℕ) (s : GraphInput) : Blocks :=
  (contexts f s).map (choices m (contexts f s).flatten)

abbrev clash (B : Blocks) (u v : Label) : Prop :=
  (∃ D ∈ B, u ∈ D ∧ v ∈ D) ∧ restrictTo u v = []

def test (B : Blocks) (u v : Label) : Bool :=
  decide (u ≠ v ∧ ¬ clash B u v)

def render (B : Blocks) : GraphInput := Encoder.render B.flatten (test B)

def compile (t m : ℕ) (s : GraphInput) : GraphInput := render (blocks (t-3) m s)

section Primitive
variable {α : Type*} [Primcodable α] {f m t : α → ℕ} {s : α → GraphInput}

theorem triple_prim : Primrec₂ triple := by
  have hg : Primrec (fun z : ℕ × ℕ × ℕ =>
      (List.range z.1).map (fun i => (0,i,0))) :=
    list_map (list_range.comp fst) (Primrec₂.mk ((const 0).pair (snd.pair (const 0))))
  have hi : Primrec (fun z : ℕ × ℕ × ℕ => z.2.1) := fst.comp snd
  have hj : Primrec (fun z : ℕ × ℕ × ℕ => z.2.2) := snd.comp snd
  exact Primrec₂.mk (list_cons.comp ((const 1).pair (hi.pair (const 0))) (list_cons.comp
    (Primrec.ite (Primrec.eq.comp hi hj)
      ((const 2).pair (hi.pair (const 0))) ((const 1).pair (hj.pair (const 0))))
    (list_cons.comp ((const 3).pair (hi.pair hj)) hg)))

theorem contexts_prim : Primrec₂ contexts :=
  Primrec₂.mk (list_map (PR.filter
    (Front.pairs_prim.comp (fst.comp snd) (fst.comp snd)) (Primrec₂.mk
      (Primrec.not.comp (edge_prim (snd.comp fst) (fst.comp snd) (snd.comp snd)))))
    (Primrec₂.mk (triple_prim.comp (fst.comp fst) snd)))

theorem restrict_prim : Primrec₂ restrictTo :=
  Primrec₂.mk (PR.filter fst (Primrec₂.mk
    (membership_prim (snd.comp fst) snd).decide))

theorem choices_prim {R A : α → Label} (hm : Primrec m) (hR : Primrec R) (hA : Primrec A) :
    Primrec (fun x => choices (m x) (R x) (A x)) :=
  list_map (PR.filter (subsets_prim.comp (PR.dedup.comp hA)) (Primrec₂.mk
    (Primrec.eq.comp (list_length.comp snd) (hm.comp fst)).decide))
    (Primrec₂.mk (restrict_prim.comp (hR.comp fst) snd))

theorem blocks_prim (hf : Primrec f) (hm : Primrec m) (hs : Primrec s) :
    Primrec (fun x => blocks (f x) (m x) (s x)) := by
  have h := contexts_prim.comp hf hs
  exact list_map h (Primrec₂.mk (choices_prim (hm.comp fst)
    (list_flatten.comp (h.comp fst)) snd))

theorem test_prim : Primrec (fun z : Blocks × Label × Label => test z.1 z.2.1 z.2.2) := by
  have h : PrimrecRel (fun D : List Label => fun p : Label × Label =>
      p.1 ∈ D ∧ p.2 ∈ D) :=
    (membership_prim fst (fst.comp snd)).and (membership_prim fst (snd.comp snd))
  have hu : Primrec (fun z : Blocks × Label × Label => z.2.1) := fst.comp snd
  have hv : Primrec (fun z : Blocks × Label × Label => z.2.2) := snd.comp snd
  have hc := (h.exists_mem_list.comp fst (hu.pair hv)).and
    (Primrec.eq.comp (restrict_prim.comp hu hv) (const []))
  exact ((Primrec.eq.comp hu hv).not.and hc.not).decide

theorem render_prim : Primrec render :=
  Encoder.render_prim (e:=test) list_flatten test_prim

theorem compile_of_prim (ht : Primrec t) (hm : Primrec m) (hs : Primrec s) :
    Primrec (fun x => compile (t x) (m x) (s x)) :=
  render_prim.comp (blocks_prim (nat_sub.comp ht (const 3)) hm hs)

theorem compile_prim (t m : ℕ) : Primrec (compile t m) :=
  compile_of_prim (const t) (const m) Primrec.id

end Primitive

open RankGap.Kneser
open RankGap.Kneser.Lift (Token valid bag live Node)

variable {f m n : ℕ}

def tag : Token (Fin n) f → Key
  | .inl a => (0,a.val,0)
  | .inr (.inl i) => (1,i.val,0)
  | .inr (.inr (.inl i)) => (2,i.val,0)
  | .inr (.inr (.inr (i,j))) => (3,i.val,j.val)

theorem tag_inj : Function.Injective (tag (n:=n) (f:=f)) := by
  rintro (a|b|c|⟨d,e⟩) (x|y|z|⟨u,v⟩) <;> simp [tag,Fin.val_inj]

theorem ground_eq :
    ((List.range f).map (fun i => (0,i,0))).toFinset =
      (Lift.ground (Fin n) f).image tag := by
  ext k
  simp only [List.mem_toFinset, Front.range_iff, Lift.ground,
    Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and]
  rfl

theorem triple_eq (f : ℕ) (i j : Fin n) :
    (triple f (i,j)).toFinset = (bag f i j).image tag := by
  by_cases h : i = j
  · subst j
    simp [triple, bag, Lift.core, Lift.second, Lift.spare, Lift.last, tag, ground_eq (n:=n)]
  · simp [triple, bag, Lift.core, Lift.second, Lift.last, tag, Fin.val_inj, h, ground_eq (n:=n)]

theorem context_iff {s : GraphInput} {C : Label} :
    C ∈ contexts f s ↔ ∃ i j : Fin s.1, valid (graph s) i j ∧ triple f (i,j) = C := by
  have he (i j : Fin s.1) : (!edge s i j) = true ↔ valid (graph s) i j := by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, edge_iff, valid]
    by_cases h : i = j
    · subst j; simp
    · simp [h]
  simp only [contexts, List.mem_map, List.mem_filter, Front.pairs_iff]
  constructor
  · rintro ⟨_,⟨⟨i,j,rfl⟩,h⟩,rfl⟩
    exact ⟨i,j,(he i j).mp h,rfl⟩
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨_,⟨⟨i,j,rfl⟩,(he i j).mpr h⟩,rfl⟩

/-- A mathematical name for a set of encoded tokens. -/
def label (R : Label) (A : Finset Key) := R.filter fun x => decide (x ∈ A)

theorem restrict_eq (R C : Label) : restrictTo R C = label R C.toFinset := by
  simp [restrictTo,label]

theorem choices_iff {C R A : Label} :
    C ∈ choices m R A ↔ ∃ T : Finset Key, Good A.toFinset m T ∧ label R T = C := by
  simp only [choices, List.mem_map, List.mem_filter, List.mem_sublists',
    decide_eq_true_eq, restrict_eq]
  constructor
  · rintro ⟨l,⟨h,h'⟩,rfl⟩
    refine ⟨l.toFinset,⟨?_, (List.toFinset_card_of_nodup
      (h.nodup (List.nodup_dedup A))).trans h'⟩,rfl⟩
    exact fun x hx => List.mem_toFinset.mpr
      (List.mem_dedup.mp (h.subset (List.mem_toFinset.mp hx)))
  · rintro ⟨T,⟨hs,hc⟩,rfl⟩
    let l := label A.dedup T
    have h : l.Sublist A.dedup := List.filter_sublist
    have he : l.toFinset = T := by
      ext x
      simp only [l, label, List.mem_toFinset, List.mem_filter, List.mem_dedup,
        decide_eq_true_eq]
      exact and_iff_right_of_imp fun hx => List.mem_toFinset.mp (hs hx)
    refine ⟨l,⟨h,?_⟩,by rw [he]⟩
    rw [← List.toFinset_card_of_nodup (h.nodup (List.nodup_dedup A)),he,hc]

theorem bag_choices_iff {R C : Label} {i j : Fin n} :
    C ∈ choices m R (triple f (i,j)) ↔ ∃ T, Good (bag f i j) m T ∧
      label R (T.image tag) = C := by
  rw [choices_iff, triple_eq]
  constructor
  · rintro ⟨S,⟨hs,hc⟩,he⟩
    obtain ⟨T,ht,rfl⟩ := Finset.subset_image_iff.mp hs
    rw [Finset.card_image_of_injective _ tag_inj] at hc
    exact ⟨T,⟨ht,hc⟩,he⟩
  · rintro ⟨T,⟨hs,hc⟩,he⟩
    exact ⟨_,⟨Finset.image_subset_image hs,
      (Finset.card_image_of_injective _ tag_inj).trans hc⟩,he⟩

variable {s : GraphInput}

abbrev Vertex (s : GraphInput) (f m : ℕ) := Node (graph s) f m
def name (v : Vertex s f m) : Label :=
  label (contexts f s).flatten (v.val.image tag)

theorem name_set (v : Vertex s f m) : (name v).toFinset = v.val.image tag := by
  obtain ⟨i,j,hv,hg⟩ := v.property
  have hc : triple f (i,j) ∈ contexts f s := context_iff.mpr ⟨i,j,hv,rfl⟩
  ext x
  simp only [name, label, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  apply and_iff_right_of_imp
  intro hx
  refine List.mem_flatten.mpr ⟨_,hc,List.mem_toFinset.mp ?_⟩
  rw [triple_eq]
  exact Finset.image_subset_image hg.1 hx

theorem name_inj : Function.Injective (name (s:=s) (f:=f) (m:=m)) := by
  intro v w h
  have he := congrArg List.toFinset h
  rw [name_set,name_set] at he
  exact Subtype.ext (Finset.image_injective tag_inj he)

theorem mem_block (v : Vertex s f m) {i j : Fin s.1} (hv : valid (graph s) i j) :
    name v ∈ choices m (contexts f s).flatten (triple f (i,j)) ↔
      Good (bag f i j) m v.val := by
  rw [bag_choices_iff]
  constructor
  · rintro ⟨T,hT,he⟩
    let u : Vertex s f m := ⟨T,i,j,hv,hT⟩
    have eq : u = v := name_inj he
    rw [← eq]
    exact hT
  · exact fun h => ⟨_,h,rfl⟩

theorem blocks_iff {D : List Label} :
    D ∈ blocks f m s ↔ ∃ i j : Fin s.1, valid (graph s) i j ∧
      choices m (contexts f s).flatten (triple f (i,j)) = D := by
  simp only [blocks, List.mem_map, context_iff]
  constructor
  · rintro ⟨_,⟨i,j,h,rfl⟩,rfl⟩
    exact ⟨i,j,h,rfl⟩
  · rintro ⟨i,j,h,rfl⟩
    exact ⟨_,⟨i,j,h,rfl⟩,rfl⟩

theorem names_list : Lists (blocks f m s).flatten (name (s:=s) (f:=f) (m:=m)) := by
  intro u
  simp only [List.mem_flatten, blocks_iff]
  constructor
  · rintro ⟨_,⟨i,j,h,rfl⟩,hu⟩
    obtain ⟨T,hT,he⟩ := bag_choices_iff.mp hu
    exact ⟨⟨T,i,j,h,hT⟩,he⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨i,j,h,hg⟩ := v.property
    exact ⟨_,⟨i,j,h,rfl⟩,(mem_block v h).mpr hg⟩

theorem disjoint_iff (v w : Vertex s f m) :
    restrictTo (name v) (name w) = [] ↔ Disjoint v.val w.val := by
  rw [← Finset.disjoint_image (f:=tag) tag_inj, ← name_set v, ← name_set w]
  simp only [restrictTo, List.filter_eq_nil_iff, decide_eq_true_eq,
    Finset.disjoint_left, List.mem_toFinset]

def common (v w : Vertex s f m) :=
  ∃ i j, valid (graph s) i j ∧ Good (bag f i j) m v.val ∧
    Good (bag f i j) m w.val ∧ Disjoint v.val w.val

theorem clash_iff (v w : Vertex s f m) :
    clash (blocks f m s) (name v) (name w) ↔ common v w := by
  simp only [clash, blocks_iff, disjoint_iff]
  constructor
  · rintro ⟨⟨_,⟨i,j,h,rfl⟩,hv,hw⟩,hd⟩
    exact ⟨i,j,h,(mem_block v h).mp hv,(mem_block w h).mp hw,hd⟩
  · rintro ⟨i,j,h,hv,hw,hd⟩
    exact ⟨⟨_,⟨i,j,h,rfl⟩,(mem_block v h).mpr hv,(mem_block w h).mpr hw⟩,hd⟩

theorem adjacency (v w : Vertex s f m) :
    test (blocks f m s) (name v) (name w) = true ↔ (Lift.graph (graph s) f m).Adj v w := by
  rw [test,decide_eq_true_eq,ne_eq,name_inj.eq_iff,clash_iff]
  rfl

/-- Every fitting rank is preserved, including ranks above the minimum. -/
theorem ranks (K : Type*) [Field K] (t m : ℕ) (s : GraphInput) (n : ℕ) :
    rankSet K (graph (compile t m s)) n =
      rankSet K (Lift.change (graph s) t m) n :=
  (Encoder.rendered_rank (G:=Lift.graph (graph s) (t-3) m)
    (e:=test (blocks (t-3) m s)) names_list name_inj adjacency K n).symm

theorem value (K : Type*) [Field K] (t m : ℕ) (s : GraphInput) :
    fractionalHaemers K (graph (compile t m s)) =
      fractionalHaemers K (Lift.change (graph s) t m) := by
  simp only [fractionalHaemers,ratios,ranks]

theorem exact_iff (K : Type*) [Field K] (t m : ℕ) (s : GraphInput) (n : ℕ) :
    optimal K (graph (compile t m s)) n ↔ optimal K (Lift.change (graph s) t m) n := by
  rw [optimal,optimal,ranks,value]

end Code

open RankGap.Kneser.Lift (change_profile)

variable (K : Type*) [Field K] {t m : ℕ}

theorem base_nonempty (x : Input) : Nonempty (Fin (three x).1) := by
  obtain ⟨M,_,hr⟩ := (profile_three ℚ x Nat.one_pos).1
  have h := M.rank_le_card_width
  rw [hr,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact ⟨⟨0,by omega⟩⟩

open scoped Classical in
/-- The exact minimum at multiples of m and the complete set of optimal sizes. -/
theorem profile (hm : 0 < m) (ht : 2*m < t) (x : Input) :
    let s := Code.compile t m (three x)
    fractionalHaemers K (graph s) = (t:ℝ)/m ∧
    (∀ d, 0 < d → IsLeast (rankSet K (graph s) (m*d))
      (t*d + if WitnessAt K x d then 0 else 1)) ∧
    (∀ n, 0 < n → (optimal K (graph s) n ↔ ∃ d, n = m*d ∧ WitnessAt K x d)) := by
  letI := base_nonempty x
  have h := change_profile hm ht (K:=K) (G:=graph (three x))
    (c:=fun d => if WitnessAt K x d then 0 else 1)
    (by intro d _; dsimp only; split <;> decide)
    (fun _ hd => profile_three K x hd)
  simp only [Code.value, Code.ranks, Code.exact_iff]
  exact ⟨h.1,h.2.1,fun n hn => by simpa using h.2.2 n hn⟩

def narrow (s : GraphInput) (t m : ℕ) : Prop :=
  fractionalHaemers K (graph s) = (t:ℝ)/m ∧
  (∀ d, 0 < d → ∃ r, IsLeast (rankSet K (graph s) (m*d)) r ∧
    (r = t*d ∨ r = t*d+1)) ∧
  (∀ n, 0 < n → optimal K (graph s) n → m ∣ n)

def attained (s : GraphInput) : Prop :=
  fractionalHaemers K (graph s) ∈ ratios K (graph s)

def family (t m : ℕ) (d : Box Unit) (e : ℕ) :=
  Code.compile t m (three (signal d e))

theorem family_prim (t m : ℕ) (d : Box Unit) : Primrec (family t m d) :=
  (Code.compile_prim t m).comp (three_prim.comp (signal_prim d))

theorem promise (hm : 0 < m) (ht : 2*m < t) (d : Box Unit) (e : ℕ) :
    narrow K (family t m d e) t m := by
  obtain ⟨hv,hr,ho⟩ := profile K hm ht (signal d e)
  refine ⟨hv,?_,?_⟩
  · intro j hj
    refine ⟨_,hr j hj,?_⟩
    split <;> simp
  · intro n hn h
    obtain ⟨j,he,_⟩ := (ho n hn).mp h
    exact ⟨j,he⟩

theorem attainment (hm : 0 < m) (ht : 2*m < t) {d : Box Unit}
    (hd : d.DetectsHalt) (e : ℕ) :
    attained K (family t m d e) ↔ Halt e := by
  have ho := (profile K hm ht (signal d e)).2.2
  rw [attained, ← optimal_iff_mem, ← signal_iff K hd, below_iff]
  constructor
  · rintro ⟨n,hn,h⟩
    obtain ⟨j,rfl,hj⟩ := (ho n hn).mp h
    exact ⟨j,Nat.pos_of_mul_pos_left hn,hj⟩
  · rintro ⟨j,hj,h⟩
    exact ⟨m*j,Nat.mul_pos hm hj,(ho _ (Nat.mul_pos hm hj)).mpr ⟨j,rfl,h⟩⟩

/-- A single primitive recursive map takes a numerator, denominator and
machine index to a graph. Its promise and answer hold over every field. -/
theorem uniform_all :
    ∃ f : ℕ × ℕ × ℕ → GraphInput, Primrec f ∧
      ∀ t m : ℕ, 0 < m → 2*m < t → ∀ (L : Type u) [Field L], ∀ e,
        narrow L (f (t,m,e)) t m ∧ (attained L (f (t,m,e)) ↔ Halt e) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  exact ⟨fun z => family z.1 z.2.1 d z.2.2,
    Code.compile_of_prim fst (fst.comp snd)
      (three_prim.comp ((signal_prim d).comp (snd.comp snd))),
    fun _ _ hm ht L _ e => ⟨promise L hm ht d e, attainment L hm ht hd e⟩⟩

/-- One primitive recursive family of finite graph codes works over every
field. The numerator and denominator need not be coprime. -/
theorem uniform (hm : 0 < m) (ht : 2*m < t) :
    ∃ f : ℕ → GraphInput, Primrec f ∧ ∀ (L : Type u) [Field L], ∀ e,
      narrow L (f e) t m ∧ (attained L (f e) ↔ Halt e) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  exact ⟨family t m d, family_prim t m d, fun L _ e =>
    ⟨promise L hm ht d e, attainment L hm ht hd e⟩⟩

/-! The weak rational test is recursively enumerable on all graph codes.
It agrees with attainment on the promise of the value alone. -/

/-- A finite ratio is at most t/m. The infimum alone need not witness this. -/
def weak (t m : ℕ) (s : GraphInput) : Prop :=
  ∃ n, 0 < n ∧ ∃ r ∈ rankSet K (graph s) n, m*r ≤ t*n

theorem at_value (hm : 0 < m) {s : GraphInput}
    (hv : fractionalHaemers K (graph s) = (t:ℝ)/m) :
    weak K t m s ↔ attained K s := by
  rw [attained, ← optimal_iff_mem]
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  rw [rational_eq hm hv]
  constructor
  · rintro ⟨r,hr,h⟩
    have hu := at_least hr
    rw [hv,div_mul_eq_mul_div,div_le_iff₀ (Nat.cast_pos.mpr hm),mul_comm (r:ℝ)] at hu
    have hl : t*n ≤ m*r := by exact_mod_cast hu
    exact ⟨r,hr,le_antisymm hl h⟩
  · exact fun ⟨r,hr,h⟩ => ⟨r,hr,h.ge⟩

/-- Disjoint union of k+1 copies, without the strict-comparison component. -/
def copies : ℕ → GraphInput → GraphInput
  | 0, s => s
  | k+1, s => join (copies k s) s

theorem copies_prim (k : ℕ) : Primrec (copies k) := by
  induction k with
  | zero => exact Primrec.id
  | succ k ih => exact join_prim.comp ih Primrec.id

theorem copies_rank (k : ℕ) {s : GraphInput} {n r : ℕ}
    (h : IsLeast (rankSet K (graph s) n) r) :
    IsLeast (rankSet K (graph (copies k s)) n) ((k+1)*r) := by
  induction k with
  | zero => simpa [copies]
  | succ k ih =>
    rw [copies,Nat.succ_mul (k+1)]
    exact join_profile ih h

theorem weak_iff (t k : ℕ) (s : GraphInput) :
    weak K t (k+1) s ↔ Postfix.Solvable K (system (copies k s) t) := by
  apply exists_congr
  intro n
  apply and_congr_right
  intro _
  rw [system_solution]
  obtain ⟨r,hr⟩ := rank_minimum K s n
  have hc := copies_rank K k hr
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨_,hc.1,(Nat.mul_le_mul_left _ (hr.2 ha)).trans h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨r,hr.1,(hc.2 ha).trans h⟩

theorem weak_re (t : ℕ) (hm : 0 < m) : REPred (weak K t m) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact re_reduces ⟨fun s => system (copies k s) t,
    (system_prim.comp (copies_prim k) (const t)).to_comp,weak_iff K t k⟩
    (Postfix.solvable_re K)

theorem weak_complete (hm : 0 < m) (ht : 2*m < t) : CompleteRE (weak K t m) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  apply CompleteRE.of_halt (weak_re K t hm)
  refine ⟨family t m d, (family_prim t m d).to_comp, fun e => ?_⟩
  exact ((at_value K hm (promise K hm ht d e).1).trans (attainment K hm ht hd e)).symm

/-- Even a semidecision procedure for the negative side cannot be
correct on all promised graphs. It may behave arbitrarily off the promise. -/
theorem not_co_re (hm : 0 < m) (ht : 2*m < t) :
    ¬ ∃ P : GraphInput → Prop, REPred P ∧
      ∀ s, narrow K s t m → (P s ↔ ¬ attained K s) := by
  rintro ⟨P,hp,h⟩
  obtain ⟨d,hd⟩ := Box.exists_detector
  apply halt_not_co_re
  apply (re_precompose hp (family_prim t m d).to_comp).of_eq
  intro e
  exact (h _ (promise K hm ht d e)).trans (not_congr (attainment K hm ht hd e))

theorem undecidable (hm : 0 < m) (ht : 2*m < t) :
    ¬ ∃ P : GraphInput → Prop, ComputablePred P ∧
      ∀ s, narrow K s t m → (P s ↔ attained K s) := by
  rintro ⟨P,hp,h⟩
  exact not_co_re K hm ht ⟨_,hp.not.to_re,fun s hs => not_congr (h s hs)⟩

/-- Even a computable bound using the whole graph code can miss every
attaining size. The minimum has error one at all the tested multiples. -/
theorem no_cutoff (hm : 0 < m) (ht : 2*m < t)
    {B : GraphInput → ℕ} (hB : Computable B) :
    ∃ s : GraphInput, ∀ (L : Type u) [Field L],
      narrow L s t m ∧ attained L s ∧
      (∀ n, 0 < n → n ≤ B s → ¬ optimal L (graph s) n) ∧
      (∀ j, 0 < j → j ≤ B s → IsLeast (rankSet L (graph s) (m*j)) (t*j+1)) := by
  obtain ⟨d,hd⟩ := Box.exists_detector
  obtain ⟨e,he,hl⟩ := late hd (time_comp (hB.comp (family_prim t m d).to_comp))
  refine ⟨family t m d e, fun L _ =>
    ⟨promise L hm ht d e, (attainment L hm ht hd e).mpr he, ?_, ?_⟩⟩
  · intro n hn hb ho
    obtain ⟨j,rfl,hw⟩ := ((profile L hm ht (signal d e)).2.2 n hn).mp ho
    exact (no_early L hl (Nat.pos_of_mul_pos_left hn) hw).not_ge
      ((Nat.le_mul_of_pos_left j hm).trans hb)
  · intro j hj hb
    have hw : ¬ WitnessAt L (signal d e) j := fun h => (no_early L hl hj h).not_ge hb
    have hr := (profile L hm ht (signal d e)).2.1 j hj
    rw [if_neg hw] at hr
    exact hr

theorem no_vertex_cutoff (hm : 0 < m) (ht : 2*m < t)
    {B : ℕ → ℕ} (hB : Computable B) :
    ∃ s : GraphInput, ∀ (L : Type u) [Field L],
      narrow L s t m ∧ attained L s ∧
      (∀ n, 0 < n → n ≤ B s.1 → ¬ optimal L (graph s) n) ∧
      (∀ j, 0 < j → j ≤ B s.1 → IsLeast (rankSet L (graph s) (m*j)) (t*j+1)) :=
  no_cutoff hm ht (hB.comp Computable.fst)

end
end RankUniversal.Graphs.Strict.Rational
