import Arithmetic.Bases.FinalRow.RotaGPForbidden

open Matrix Module Submodule Set
open scoped Classical

noncomputable section
namespace Rota.Field5.GP

variable {K : Type*} [Field K]

private def part (m : Row → Fin 3 → Vec K) (t : Tri) (i : Row) : Flat K :=
  pairFlat (residual m t) i

private lemma part_rank (m : Row → Fin 3 → Vec K) (t : Tri) (i : Row) :
    finrank K (part m t i) ≤ 2 := rank_pair_le _ _

private lemma rest_dist (i : Fin 3) : rest i false ≠ rest i true :=
  (rest_inj i).ne (by decide)

private lemma rest_disj :
    ∀ a b : Fin 3, a ≠ b → ∃ e f : Bool,
      rest a e = rest b f ∧ rest a e ≠ rest a (!e) ∧
      rest a e ≠ rest b (!f) ∧ rest a (!e) ≠ rest b (!f) := by decide +kernel

private lemma row_choices :
    ∀ i : Row, ∃ j k l, j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by decide +kernel

private lemma part_eq (m : Row → Fin 3 → Vec K) (t : Tri) (i : Row) (e : Bool) :
    part m t i = span K {m i (rest (t i) e), m i (rest (t i) (!e))} := by
  cases e
  · rfl
  · exact congrArg (span K) (Set.pair_comm _ _)

variable {m : Row → Fin 3 → Vec K}

private lemma part_top (h : General m) (t : Tri) {i j k : Row}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (z : Fin 3) :
    part m t i ⊔ part m t j ⊔ span K {m k z} = ⊤ :=
  h.five hij hik (rest_dist _) (rest_dist _) (Or.inl hjk)

private lemma part_disjoint (h : General m) (t : Tri) {i j k : Row}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (part m t i) (part m t j) :=
  (split_ranks (part_rank m t i) (part_rank m t j) (span_single_bound _)
    (part_top h t hij hik hjk 0)).2.1

lemma at_most_one (h : General m) (t u : Tri) (i : Row)
    (hfix : ∀ j, j ≠ i → t j = u j)
    (ht : HasLine (residual m t)) (hu : HasLine (residual m u)) : t i = u i := by
  obtain ⟨j,k,l,hj,hk,hl,hjk,hjl,hkl⟩ := row_choices i
  obtain ⟨P,hP,hp⟩ := ht
  obtain ⟨Q,hQ,hq⟩ := hu
  have ep (r : Row) : ¬ Disjoint P (part m t r) := hp r
  have eq (r : Row) (hr : r ≠ i) : ¬ Disjoint Q (part m t r) := by
    unfold part pairFlat residual
    rw [hfix r hr]
    exact hq r
  have hd := part_disjoint h t hjk hj hk
  have h4 := (split_ranks (part_rank m t j) (part_rank m t k)
    (span_single_bound _) (part_top h t hjk hj hk 0)).1
  have h5 : part m t j ⊔ part m t k ⊔ part m t l = ⊤ := by
    apply top_unique
    have hle : span K {m l (rest (t l) false)} ≤ part m t l :=
      (span_singleton_le_iff_mem _ _).2 left_span
    exact le_trans (part_top h t hjk hjl hkl _).ge (sup_le_sup le_rfl hle)
  have he := unique_line hP hQ (part_rank m t j) (part_rank m t k)
    (part_rank m t l) h4 h5 hd (part_disjoint h t hjl hj hl)
    (part_disjoint h t hkl hk hl) (ep _) (ep _) (ep _) (eq _ hj) (eq _ hk) (eq _ hl)
  by_contra ne
  obtain ⟨e,f,hef,h1,h2,h3⟩ := rest_disj _ _ ne
  have hy := ep i
  have hz : ¬ Disjoint Q (part m u i) := hq i
  rw [part_eq _ _ _ e] at hy
  rw [← he,part_eq _ _ _ f,← hef] at hz
  exact forbidden_pairs (part_rank m t j) (part_rank m t k) hP.le
    (plane_le_disjoint hP.le (ep _) (ep _) hd) (ep _)
    (h.five hj hj (rest_dist _) h1 (Or.inr ⟨h2,h3⟩))
    (part_top h t hjk hj hk _) hy hz

lemma neighbors (h : General m) (t : Tri) (i : Row) (a : Fin 3) :
    ∃ b, b ≠ a ∧ ¬ HasLine (residual m (Function.update t i b)) := by
  by_contra! hn
  have he := at_most_one h (Function.update t i (rest a false))
    (Function.update t i (rest a true)) i
    (fun j hj ↦ by simp [Function.update_of_ne hj])
    (hn _ (rest_ne a false).symm) (hn _ (rest_ne a true).symm)
  simp only [Function.update_self] at he
  exact rest_dist _ he

end Rota.Field5.GP
