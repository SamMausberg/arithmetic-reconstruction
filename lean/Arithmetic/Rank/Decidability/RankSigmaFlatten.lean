import Arithmetic.Rank.Decidability.RankSigmaUpper

/-!
Flatten an arbitrary finite matrix to a list of postfix rows. Repeated
rows or columns in the listing cause no change in rank. The only
requirements are coverage and distinct variable names.
-/
namespace RankUniversal.Postfix
open NCPoly

variable {ι σ τ α β K : Type*} [Field K]

def grid (u : ι → ℕ) (F : Matrix σ τ (Expr ι)) (a : List σ) (b : List τ) : Grid :=
  a.map fun i => b.map fun j => serialize u (F i j)

def data (cap : ℕ) (u : ι → ℕ) (F : Matrix σ τ (Expr ι)) (a : List σ) (b : List τ) :
    Instance := (cap,a.length,b.length,grid u F a b)

def Covers (a : List α) := ∀ i : α, i ∈ a

theorem Covers.onto {a : List α} (h : Covers a) : Function.Surjective a.get :=
  fun i => List.get_of_mem (h i)

theorem grid_entry (cap : ℕ) (u : ι → ℕ) (F : Matrix σ τ (Expr ι))
    (a : List σ) (b : List τ) (i : Fin a.length) (j : Fin b.length) :
    word (data cap u F a b) i j = serialize u (F (a.get i) (b.get j)) := by
  unfold word data grid
  simp only
  simp [List.getD]

theorem sampled_le [Fintype σ] [Fintype τ] [Fintype β]
    (M : Matrix σ τ K) (f : α → σ) (g : β → τ) :
    (M.submatrix f g).rank ≤ M.rank := by
  obtain ⟨A,B,h⟩ := rank_factors M
  apply rank_of_factor (A := A.submatrix f id) (B := B.submatrix id g)
  exact congrArg (fun N => Matrix.submatrix N f g) h

theorem sampled_eq [Fintype σ] [Fintype τ] [Fintype α] [Fintype β]
    (M : Matrix σ τ K) {f : α → σ} {g : β → τ}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    (M.submatrix f g).rank = M.rank := by
  choose r hr using hf
  choose c hc using hg
  have he : (M.submatrix f g).submatrix r c = M := by
    ext i j
    simp [hr,hc]
  have h := sampled_le (M.submatrix f g) r c
  rw [he] at h
  exact le_antisymm (sampled_le _ _ _) h

variable [Fintype σ] [Fintype τ] (cap : ℕ) (u : ι → ℕ)
    (F : Matrix σ τ (Expr ι)) {a : List σ} {b : List τ}

theorem data_rank (ha : Covers a) (hb : Covers b) {n : ℕ}
    (X : Fin (cap+1) → Matrix (Fin n) (Fin n) K) :
    NCPoly.rank (matrix (data cap u F a b)) X =
      NCPoly.rank F (fun i => X (index cap (u i))) := by
  let f : (Fin a.length × Fin n) → (σ × Fin n) := Prod.map a.get id
  let g : (Fin b.length × Fin n) → (τ × Fin n) := Prod.map b.get id
  have hf : Function.Surjective f := ha.onto.prodMap Function.surjective_id
  have hg : Function.Surjective g := hb.onto.prodMap Function.surjective_id
  let M := NCPoly.expand F (fun i => X (index cap (u i)))
  have he : NCPoly.expand (matrix (data cap u F a b)) X = M.submatrix f g := by
    apply Matrix.ext
    rintro ⟨i,v⟩ ⟨j,w⟩
    change eval X ((syntaxOps cap).run (word (data cap u F a b) i j)) v w = _
    rw [grid_entry,eval_serialize]
    rfl
  unfold NCPoly.rank
  rw [he]
  exact sampled_eq M hf hg

theorem data_costs (ha : Covers a) (hb : Covers b)
    (hu : Function.Injective (fun i => index cap (u i))) (K : Type*) [Field K] :
    NCPoly.costs K (matrix (data cap u F a b)) = NCPoly.costs K F := by
  ext x
  constructor
  · rintro ⟨n,hn,X,rfl⟩
    exact ⟨n,hn,fun i => X (index cap (u i)),by rw [data_rank cap u F ha hb]⟩
  · rintro ⟨n,hn,X,rfl⟩
    let Y := Function.extend (fun i => index cap (u i)) X 0
    have he : (fun i => Y (index cap (u i))) = X :=
      funext fun i => hu.extend_apply X 0 i
    exact ⟨n,hn,Y,by rw [data_rank cap u F ha hb,he]⟩

theorem all_expressible [Fintype ι] (F : Matrix σ τ (Expr ι)) :
    ∃ s : Instance, ∀ (K : Type*) [Field K], NCPoly.costs K (matrix s) = NCPoly.costs K F := by
  let v := Fintype.equivFin ι
  let w := fun i => (v i).val
  have hi : Function.Injective (fun i => index (Fintype.card ι) (w i)) := by
    intro i j h
    have he := congrArg Fin.val h
    simp only [index,w,min_eq_left (v i).isLt.le,min_eq_left (v j).isLt.le] at he
    exact v.injective (Fin.ext he)
  have hs : Covers (Finset.univ.toList : List σ) := by intro i; simp
  have ht : Covers (Finset.univ.toList : List τ) := by intro i; simp
  exact ⟨_,fun K _ => data_costs _ _ F hs ht hi K⟩

end RankUniversal.Postfix
