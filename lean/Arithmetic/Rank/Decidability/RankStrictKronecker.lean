import Arithmetic.Rank.Decidability.RankStrictCompress
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
The Kronecker-product upper bound gives the opposite inequality.
We also provide a primitive recursive compiler for strong products on
the graph codes used in the effective theorems.
-/
namespace RankUniversal.Graphs.Strict
open RankGap.Graph922 RankGap.Profiles Primrec
open scoped Kronecker
noncomputable section

variable {K α β : Type*} [Field K] [Fintype α] [Fintype β]

theorem rank_kron (A : Matrix α α K) (B : Matrix β β K) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨L,R,h⟩ := NCPoly.rank_factors A
  obtain ⟨X,Y,g⟩ := NCPoly.rank_factors B
  refine le_trans ((factored (γ := Fin A.rank × Fin B.rank) (A ⊗ₖ B)).2 ?_) (by simp)
  refine ⟨L ⊗ₖ X,R ⊗ₖ Y,?_⟩
  rw [←Matrix.mul_kronecker_mul,←h,←g]

variable {G : SimpleGraph α} {H : SimpleGraph β} {n m a b : ℕ}

theorem strong_upper (ha : a ∈ rankSet K G n) (hb : b ∈ rankSet K H m) :
    ∃ r ∈ rankSet K (strong G H) (n*m), r ≤ a*b := by
  obtain ⟨A,hA,rfl⟩ := ha
  obtain ⟨B,hB,rfl⟩ := hb
  let e := (Equiv.prodProdProdComm α (Fin n) β (Fin m)).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  let f : Fin (n*m) ≃ Fin n × Fin m := finProdFinEquiv.symm
  let M := Matrix.reindex e e (A ⊗ₖ B)
  have hx (i j : α × β) (u v : Fin (n*m)) :
      M (i,u) (j,v) = A (i.1,(f u).1) (j.1,(f v).1)*B (i.2,(f u).2) (j.2,(f v).2) := rfl
  refine ⟨M.rank,⟨M,⟨?_,?_⟩,rfl⟩,?_⟩
  · intro i u v
    rw [hx,hA.1,hB.1]
    split_ifs with h₁ h₂ h₃ <;> simp only [one_mul,zero_mul,mul_zero]
    all_goals first | exact False.elim (h₃ (f.injective (Prod.ext h₁ h₂))) |
      subst v; contradiction
  · intro i j hne hno u v
    rw [hx]
    by_cases hp : i.1 = j.1 ∨ G.Adj i.1 j.1
    · have hq : ¬(i.2 = j.2 ∨ H.Adj i.2 j.2) := fun h => hno ⟨hne,hp,h⟩
      rw [hB.2 _ _ (not_or.mp hq).1 (not_or.mp hq).2,mul_zero]
    · rw [hA.2 _ _ (not_or.mp hp).1 (not_or.mp hp).2,zero_mul]
  · rw [show M = Matrix.reindex e e (A ⊗ₖ B) from rfl,Matrix.rank_reindex]
    exact rank_kron A B

def prodEdge (s t : GraphInput) (x y : ℕ × ℕ) : Bool :=
  decide (x ≠ y ∧ (x.1 = y.1 ∨ edge s x.1 y.1 = true) ∧
    (x.2 = y.2 ∨ edge t x.2 y.2 = true))

theorem prodEdge_prim {γ : Type*} [Primcodable γ] {s t : γ → GraphInput}
    {x y : γ → ℕ × ℕ} (hs : Primrec s) (ht : Primrec t) (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => prodEdge (s a) (t a) (x a) (y a)) := by
  have he := ((Primrec.eq.comp (fst.comp hx) (fst.comp hy)).or
    (Primrec.eq.comp (edge_prim hs (fst.comp hx) (fst.comp hy)) (const true)))
  have hf := ((Primrec.eq.comp (snd.comp hx) (snd.comp hy)).or
    (Primrec.eq.comp (edge_prim ht (snd.comp hx) (snd.comp hy)) (const true)))
  exact ((Primrec.eq.comp hx hy).not.and (he.and hf)).decide

def product (s t : GraphInput) :=
  Encoder.render (List.range s.1 ×ˢ List.range t.1) (prodEdge s t)

theorem product_prim : Primrec₂ product :=
  Primrec₂.mk (Encoder.render_prim (e := fun z => prodEdge z.1 z.2)
    (PR.product (list_range.comp (fst.comp fst)) (list_range.comp (fst.comp snd)))
    (prodEdge_prim (fst.comp fst) (snd.comp fst) (fst.comp snd) (snd.comp snd)))

variable (K) (s t : GraphInput)

theorem product_profile (n : ℕ) :
    rankSet K (graph (product s t)) n = rankSet K (strong (graph s) (graph t)) n := by
  let g (p : Fin s.1 × Fin t.1) := (p.1.val,p.2.val)
  have hi : Function.Injective g := by
    intro i j h
    exact Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)
  have he (i j : Fin s.1 × Fin t.1) :
      prodEdge s t (g i) (g j) = true ↔ (strong (graph s) (graph t)).Adj i j := by
    rw [prodEdge,decide_eq_true_eq,ne_eq,hi.eq_iff]
    simp only [g,edge_iff,Fin.val_inj,strong]
  exact (Encoder.rendered_rank ((Lists.range _).product (Lists.range _)) hi he K n).symm

theorem product_lower (n : ℕ) :
    cost K s (cost K t n) ≤ cost K (product s t) n := by
  have hm := (minimum K (graph (product s t)) n).1
  rw [product_profile] at hm
  obtain ⟨M,hM,h⟩ := hm
  exact (strong_compress (graph s) (graph t) M hM).trans h.le

theorem product_upper (n m : ℕ) :
    cost K (product s t) (n*m) ≤ cost K s n*cost K t m := by
  obtain ⟨r,hr,hle⟩ := strong_upper (minimum K (graph s) n).1 (minimum K (graph t) m).1
  rw [←product_profile] at hr
  exact ((minimum K _ _).2 hr).trans hle

theorem product_value : val K (product s t) = val K s * val K t := by
  have hs : 0 ≤ val K s := (glb K s).2 (lower_zero K _)
  have ht : 0 ≤ val K t := (glb K t).2 (lower_zero K _)
  apply le_antisymm
  · apply (IsGLB.mul_right ht (glb K s)).2
    rintro _ ⟨x,hx,rfl⟩
    apply (IsGLB.mul_left (lower_zero K _ hx) (glb K t)).2
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨n,hn,a,ha,rfl⟩ := hx
    obtain ⟨m,hm,b,hb,rfl⟩ := hy
    obtain ⟨r,hr,hle⟩ := strong_upper ha hb
    rw [←product_profile] at hr
    dsimp only
    rw [div_mul_div_comm,←Nat.cast_mul,←Nat.cast_mul]
    exact (value_le (Nat.mul_pos hn hm) hr).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _))
  · apply (glb K _).2
    rintro _ ⟨n,hn,r,hr,rfl⟩
    let d := cost K t n
    have hl : val K s * d ≤ cost K s d := by
      rcases Nat.eq_zero_or_pos d with hd|hd
      · rw [hd,Nat.cast_zero,mul_zero]
        exact Nat.cast_nonneg _
      exact (le_div_iff₀ (Nat.cast_pos.mpr hd)).mp (value_le hd (minimum K _ _).1)
    have hle : cost K s d ≤ r := (product_lower K s t n).trans ((minimum K _ _).2 hr)
    have hw := mul_le_mul_of_nonneg_left (value_le hn (minimum K (graph t) n).1) hs
    rw [←mul_div_assoc] at hw
    exact hw.trans (div_le_div_of_nonneg_right (hl.trans (Nat.cast_le.mpr hle)) (Nat.cast_nonneg _))

end
end RankUniversal.Graphs.Strict
