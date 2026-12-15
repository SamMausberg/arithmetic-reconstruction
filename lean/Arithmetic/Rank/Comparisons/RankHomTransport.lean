import Arithmetic.Rank.Comparisons.RankHomRender

/-! Order invariance under relabeling and correctness of the binary renderer. -/
namespace RankHom

variable {K : Type*} [Field K] {ι κ U V : Type} [Fintype ι] [Fintype κ]
  [Fintype U] [Fintype V]

theorem move_pencil (e : ι ≃ κ) (f : U ≃ V)
    {A : ι → Matrix U U K} {C : κ → Matrix V V K}
    (h : ∀ t i j, C (e t) (f i) (f j) = A t i j)
    {Y Z : Type} [Fintype Y] [Fintype Z] (T : κ → Matrix Y Z K) :
    (pencil C T).rank = (pencil A (T ∘ e)).rank := by
  have he : Matrix.reindex (f.symm.prodCongr (Equiv.refl Y)) (f.symm.prodCongr (Equiv.refl Z))
      (pencil C T) = pencil A (T ∘ e) := by
    ext ⟨i,y⟩ ⟨j,z⟩
    change (∑ u, C u (f i) (f j) * T u y z) = (∑ t, A t i j * T (e t) y z)
    rw [← e.sum_comp]
    simp_rw [h]
  rw [← he,Matrix.rank_reindex]

theorem move_order (e : ι ≃ κ) (f : U ≃ V)
    {A B : ι → Matrix U U K} {C D : κ → Matrix V V K}
    (h : ∀ t i j, C (e t) (f i) (f j) = A t i j)
    (g : ∀ t i j, D (e t) (f i) (f j) = B t i j) :
    Order C D ↔ Order A B := by
  rw [order_iff,order_iff]
  constructor
  · intro ho Y Z _ _ T
    have he := ho Y Z (T ∘ e.symm)
    rw [move_pencil e f h,move_pencil e f g] at he
    simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using he
  · intro ho Y Z _ _ T
    rw [move_pencil e f h,move_pencil e f g]
    exact ho _ _ _

namespace Render
open RankLinear Three
variable {I J A B : Type} [DecidableEq A] [DecidableEq B]
  {l : List A} {r : List B} {a : Names I A l} {b : Names J B r}
  {F G : Selector I J} {S T : Selector A B}

theorem entry (h : Shows a b F S) {m : ℕ} (e : I × I ≃ Ports m)
    (he : ∀ i, atPos (alphabet l) ((a.prod a).f i) = (e i).val)
    (t : Fin 3) (p q : J × Ports m) :
    decode (grid l r).length (print l r S) t (a.position b e p) (a.position b e q) =
      lift (coeff F ∘ e.symm) t p q := by
  classical
  have num (i : Ports m) : atPos (alphabet l) ((a.prod a).f (e.symm i)) = i.val := by
    rw [he,e.apply_symm_apply]
  have h₁ : bit l S t.val (a.labels b e p) (a.labels b e q) = true ↔
      (if t = 0 then (p.1 = q.1 ∧ p.2.val = q.2.val+1)
       else if t = 1 then p = q ∧ p.2 ≠ 0
       else p.2 = 0 ∧ F.pick p.1 q.1 = some (e.symm q.2)) := by
    have eq : (a.labels b e p = a.labels b e q) ↔ p = q := (a.label_inj b e).eq_iff
    have hh : S.pick (b.f p.1) (b.f q.1) = some ((a.prod a).f (e.symm q.2)) ↔
        F.pick p.1 q.1 = some (e.symm q.2) := by
      rw [h p.1 q.1]
      cases F.pick p.1 q.1 with
      | none => simp
      | some z =>
          change some ((a.prod a).f z) = some ((a.prod a).f (e.symm q.2)) ↔ _
          simp [(a.prod a).inj.eq_iff]
    unfold bit
    simp only [Names.labels] at eq ⊢
    have ht : t.val = 1 ↔ t = 1 := by rw [Fin.ext_iff]; rfl
    simp [num,b.inj.eq_iff,eq,hh,ht,Fin.val_eq_zero_iff]
  have mem := listed (t := t) l r S ((a.label_list b e).mem p) ((a.label_list b e).mem q)
  unfold decode lift coeff
  simp only [Matrix.of_apply,Function.comp_apply]
  change (if (t.val,atPos (grid l r) (a.labels b e p),atPos (grid l r) (a.labels b e q))
    ∈ print l r S then 1 else (0:ℤ)) = _
  rw [if_congr (mem.trans h₁) rfl rfl]
  split_ifs <;> simp_all

theorem rendered [Fintype I] [Fintype J] [Nonempty I]
    (K : Type*) [Field K] (h : Shows a b F S) (g : Shows a b G T) :
    Dominates K (code l r S T) ↔ Order (cast K (coeff F)) (cast K (coeff G)) := by
  obtain ⟨m,e,he⟩ := a.number
  let C (P : Selector I J) := cast K (coeff P) ∘ e.symm
  have hh {P : Selector I J} {R : Selector A B} (hp : Shows a b P R)
      (t : Fin 3) (i j : J × Ports m) :
      cast K (decode (grid l r).length (print l r R)) t
      (a.position b e i) (a.position b e j) = lift (C P) t i j := by
    rw [show lift (C P) = cast K (lift (coeff P ∘ e.symm)) from
      (lift_cast _).symm]
    exact congrArg (Int.castRingHom K) (entry hp e he t i j)
  exact (move_order (Equiv.refl (Fin 3)) (a.position b e) (hh h) (hh g)).trans
    ((Three.order (C F) (C G)).trans
      (move_order e.symm (Equiv.refl J) (A := C F) (B := C G)
        (fun _ _ _ => rfl) (fun _ _ _ => rfl)).symm)

end Render
end RankHom
