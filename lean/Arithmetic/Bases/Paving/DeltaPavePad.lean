import Arithmetic.Bases.Paving.DeltaPaveBasics
import Arithmetic.Bases.Arrays.RotaEquitable

/-! An equitable assignment with an extra row supplies the initial locks. -/
noncomputable section
open scoped Classical
open Set Function
namespace Rota.Delta.Pave
variable {α ι : Type*} [Fintype α] [Fintype ι] {n : ℕ}
    {R : Rank α} {B : ι → Set α} {A : ι → Fin n → α}
    {F G S : Set α} {i : ι} {j l : Fin n}

lemma Input.enumeration (X : Input R B n) (i : ι) :
    ∃ b : Fin n → α, BijOn b univ (B i) := by
  have hc : (B i).ncard = n := X.size i
  have hh : (B i).Nonempty := (ncard_pos (Set.toFinite _)).mp (hc.symm ▸ X.pos)
  letI : Nonempty α := ⟨hh.choose⟩
  apply (Set.toFinite univ).exists_bijOn_of_encard_eq
  rw [← (Set.toFinite _).cast_ncard_eq,← (Set.toFinite _).cast_ncard_eq,ncard_univ,Nat.card_fin,hc]

lemma fin_bij {f : Fin n → Fin n} (h : Injective f) : BijOn f univ univ := by
  have he := h.injOn (s:=univ) |>.bijOn_image
  rwa [eq_of_subset_of_ncard_le (subset_univ _) (ncard_image_of_injective _ h).ge] at he

private lemma pad_quota {τ : Type*} [Fintype τ] {d : ℕ}
    (hr : Fintype.card τ = n*n) (f : τ → Bool)
    (hf : {x | f x = true}.ncard = n*d) :
    ∀ t, {x | f x = t}.ncard = n * (if t then d else n-d) := by
  intro t
  cases t
  · have hh := ncard_add_ncard_compl {x | f x = true}
    have he : {x | f x = true}ᶜ = {x | f x = false} := by ext; simp
    rw [hf,he,Nat.card_eq_fintype_card,hr] at hh
    simp only [Bool.false_eq_true,if_false,Nat.mul_sub]
    omega
  exact hf

private lemma pad_result {T : Type*} [Fintype T]
    (c : T → Fin n) (b : T → Bool) (d : ℕ)
    (hc : ∀ j, {u | b u = true ∧ c u = j}.ncard = d)
    (U : Set T) (hu : U.ncard+n ≤ n*d+1) (hd : 1 ≤ d)
    (hi : InjOn c U)
    (E : Set (Fin n)) (hE : ∀ j ∈ E, {u | b u = true ∧ c u = j} ⊆ U) :
    E.ncard ≤ 1 := by
  by_cases he : E.Nonempty
  · obtain ⟨j,hj⟩ := he
    have hle : d ≤ 1 := by
      rw [← hc j]
      exact (ncard_le_one_iff (Set.toFinite _)).mpr fun hx hy ↦
        hi (hE _ hj hx) (hE _ hj hy) (hx.2.trans hy.2.symm)
    have hd' : d = 1 := by omega
    rw [hd',mul_one] at hu
    have hh : E ⊆ c '' U := by
      intro l hl
      have hpos : 0 < {u | b u = true ∧ c u = l}.ncard := (hc l).symm ▸ hd
      obtain ⟨u,hu⟩ := (ncard_pos (Set.toFinite _)).mp hpos
      exact ⟨u,hE _ hl hu,hu.2⟩
    exact (ncard_le_ncard hh).trans ((ncard_image_le (s:=U) (f:=c)).trans (by omega))
  simp [not_nonempty_iff_eq_empty.mp he]

lemma Input.padded (X : Input R B n) (G : Set α) (hg : ∀ i, ¬ B i ⊆ G) :
    ∃ A : ι → Fin n → α, Proper B A ∧ {j | column A j ⊆ G}.ncard ≤ 1 := by
  choose b hb using X.enumeration
  let a := ∑ i, {k | b i k ∉ G}.ncard
  let d := a/n+1
  obtain ⟨D,_,hD⟩ := exists_subset_card_eq
    (show n-a%n ≤ (univ : Set (Fin n)).ncard by rw [ncard_univ,Nat.card_fin]; omega)
  have ht : D.ncard + a = n*d := by
    have hm := Nat.mod_add_div a n
    have hl := Nat.mod_lt a X.pos
    rw [hD,show n*d = n*(a/n)+n by unfold d; ring]
    omega
  have ha : n ≤ a+1 := by
    have hh : Fintype.card ι ≤ a := by
      have : ∀ i, 1 ≤ {k | b i k ∉ G}.ncard := by
        intro i
        obtain ⟨x,hx,hg'⟩ := not_subset.mp (hg i)
        obtain ⟨j,_,rfl⟩ := (hb i).surjOn hx
        exact (ncard_pos (Set.toFinite _)).mpr ⟨j,hg'⟩
      simpa only [ncard_univ,Nat.card_eq_fintype_card,mul_one]
        using many (s:=(univ : Set ι)) (fun i _ ↦ this i)
    have := X.rows
    omega
  let tag : Option ι → Fin n → Prop
    | none => (· ∈ D)
    | some i => fun j ↦ b i j ∉ G
  let cls : Option ι → Fin n → Option α
    | none => fun _ ↦ none
    | some i => fun j ↦ some (b i j)
  let row : (Option ι × Fin n) → Option ι := Prod.fst
  let block : (Option ι × Fin n) → Bool := fun u ↦ decide (tag u.1 u.2)
  let label : (Option ι × Fin n) → Option α := fun u ↦ cls u.1 u.2
  have hr (i : Option ι) : {u | row u = i}.ncard = n := by
    have he : {u | row u = i} = ({i} ×ˢ univ : Set (Option ι × Fin n)) := by
      ext; simp [row]
    rw [he,ncard_prod,ncard_singleton,ncard_univ,Nat.card_fin,one_mul]
  have hcard : Fintype.card (Option ι × Fin n) = n*n := by
    simp only [Fintype.card_prod,Fintype.card_option,Fintype.card_fin,X.rows]
  have hout : {u | block u = true}.ncard = n*d := by
    rw [count_prod,Fintype.sum_option,← ht]
    simp [block,tag,a]
  have hcls (g : Bool) (p : Option α) : {u | block u = g ∧ label u = p}.ncard ≤ n := by
    cases p with
    | none =>
      refine (ncard_le_ncard (t:={u | row u = none}) ?_).trans_eq (hr none)
      rintro ⟨_|i,j⟩ h
      · rfl
      simp [label,cls] at h
    | some p =>
      have hi : InjOn row {u | block u = g ∧ label u = some p} := by
        rintro ⟨i,j⟩ hx ⟨k,l⟩ hy he
        change i = k at he
        subst k
        cases i with
        | none => simp [label,cls] at hx
        | some i =>
          have hh : b i j = b i l := Option.some.inj (hx.2.trans hy.2.symm)
          exact Prod.ext rfl ((hb i).injOn (mem_univ _) (mem_univ _) hh)
      rw [← ncard_image_of_injOn hi]
      exact (ncard_le_ncard (subset_univ _)).trans_eq (by simp [Nat.card_eq_fintype_card,X.rows])
  obtain ⟨c,hrow,hb',hi⟩ := Rota.equitable row block label n
    (fun t ↦ if t then d else n-d) hr (pad_quota hcard block hout) hcls
  have hperm (i : ι) (j : Fin n) : ∃ l, c (some i,l) = j := by
    obtain ⟨⟨r,l⟩,hr,hc⟩ := (hrow (some i)).surjOn (mem_univ j)
    change r = some i at hr
    subst r
    exact ⟨l,hc⟩
  choose e he using hperm
  let A : ι → Fin n → α := fun i j ↦ b i (e i j)
  have hinj (i : ι) : Injective (e i) := by
    intro j l hh
    exact (he i j).symm.trans ((congrArg (fun k ↦ c (some i,k)) hh).trans (he i l))
  refine ⟨A,⟨fun i ↦ (hb i).comp (fin_bij (hinj i)),?_⟩,?_⟩
  · intro j i k ha
    change b i (e i j) = b k (e k j) at ha
    have h : (some i,e i j) = (some k,e k j) := by
      apply hi (block (some i,e i j)) (some (b i (e i j)))
      · exact ⟨rfl,rfl⟩
      · simp [label,block,tag,cls,ha]
      exact (he i j).trans (he k j).symm
    exact Option.some.inj (congrArg Prod.fst h)
  let U : Set (Option ι × Fin n) := Prod.mk none '' D
  have hu : U.ncard + n ≤ n*d + 1 := by
    have : U.ncard ≤ D.ncard := ncard_image_le
    omega
  have hu' : U ⊆ {u | row u = none} := by rintro _ ⟨_,_,rfl⟩; rfl
  apply pad_result c block d (hb' true) U hu (Nat.succ_pos _) ((hrow none).injOn.mono hu')
  intro j hj
  rintro ⟨_|i,l⟩ ⟨ht,hc⟩
  · exact ⟨l,of_decide_eq_true ht,rfl⟩
  have hh : (some i,l) = (some i,e i j) :=
    (hrow (some i)).injOn (x₁:=(some i,l)) (x₂:=(some i,e i j)) rfl rfl
      (hc.trans (he i j).symm)
  have hle : l = e i j := congrArg Prod.snd hh
  have hng : b i l ∉ G := by simpa [block,tag] using ht
  rw [hle] at hng
  exact (hng (hj (column_mem A i j))).elim

end Rota.Delta.Pave
