import Arithmetic.Bases.FinalRow.RotaFieldVary

/-!
# Excluding nonconstant projector diagonals

For a fixed full column, at least three opposite columns vary away from
any prescribed position. The sets of varying columns for two choices
must therefore intersect. This propagates the reciprocal profile and
contradicts the sum of the projectors.
-/
open Matrix Finset
open scoped Classical

noncomputable section
namespace Rota.Field5.Two

variable {K : Type*} [Field K] {X Y : Frame K}

def varying (X Y : Frame K) (a i : Idx) : Finset Idx :=
  univ.filter (fun b ↦ Varies (ratio X Y a b) i)

@[simp] theorem mem_varying {a b i : Idx} :
    b ∈ varying X Y a i ↔ Varies (ratio X Y a b) i := by simp [varying]

variable (h2 : (2 : K) = 0) (ht : Twisted X Y) {a : Idx} (ha : Solid (X.x a))
include h2 ht ha

theorem vary_bound (i : Idx) : 3 ≤ #(varying X Y a i) := by
  have hd : #(univ.erase i) + #(varying X Y a i)ᶜ ≤ 6 := by
    apply Y.dim_one _ _ (X.x a)
    intro b hb
    have hn := mt mem_varying.mpr (mem_compl.mp hb)
    obtain ⟨p, hp⟩ := not_not.mp hn
    exact ratio_scale h2 ht ha (p := p) (fun j hj ↦ hp j (ne_of_mem_erase hj))
  rw [card_erase_of_mem (mem_univ i), card5] at hd
  have hv := card_compl5 (varying X Y a i)
  omega

theorem pattern_opposite {i : Idx} {t : K} (hp : Pattern (X.profile a) i t)
    (hy : ∃ b, Solid (Y.x b)) :
    Y.Dense ∧ ∃ b q, t * q = 1 ∧ Pattern (Y.profile b) i q := by
  obtain ⟨c, hc⟩ := hy
  obtain ⟨b, hb, hv⟩ := inter_of_sum
    (show 5 < #(solids Y) + #(varying X Y a i) from
      lt_of_lt_of_le (by decide : 5 < 3 + 3)
        (Nat.add_le_add (solids_bound h2 ht.swap hc) (vary_bound h2 ht ha i)))
  have hf := mem_solids.mp hb
  obtain ⟨q, hq, hpat⟩ := vary_pattern h2 ht ha hp hf (mem_varying.mp hv)
  have hn := right_ne_zero_of_mul (hq.trans_ne one_ne_zero)
  exact ⟨dense_of_nonzero_profile h2 ht.swap hf (hpat.solid hn), b, q, hq, hpat⟩

theorem no_same {i : Idx} {t : K} (hp : Pattern (X.profile a) i t) (hy : Y.Dense)
    {c : Idx} (hc : Solid (X.x c)) : ¬ Same (X.profile c) := by
  intro hs
  have hd : #(univ.erase i) + #(varying X Y a i) ≤ 6 := by
    apply Y.dim_one _ _ (X.x c)
    intro b hb
    obtain ⟨q, _, hq⟩ := vary_pattern h2 ht ha hp (hy b) (mem_varying.mp hb)
    obtain ⟨r, hr⟩ := scale_off h2 ht hc hs (hy b) hq
    exact ⟨r, fun j hj ↦ hr j (ne_of_mem_erase hj)⟩
  rw [card_erase_of_mem (mem_univ i), card5] at hd
  have hv := vary_bound h2 ht ha i
  omega

theorem agree_pattern {i : Idx} {t : K} (hp : Pattern (X.profile a) i t) (hy : Y.Dense)
    {c : Idx} (hc : Solid (X.x c)) : Pattern (X.profile c) i t := by
  obtain ⟨j, u, hu⟩ := (profile_shape h2 ht hc ⟨0, hy 0⟩).resolve_left
    (no_same h2 ht ha hp hy hc)
  obtain ⟨b, hb, hb'⟩ := inter_of_sum
    (show 5 < #(varying X Y a i) + #(varying X Y c j) from
      lt_of_lt_of_le (by decide : 5 < 3 + 3)
        (Nat.add_le_add (vary_bound h2 ht ha i) (vary_bound h2 ht hc j)))
  obtain ⟨q, hq, hpb⟩ := vary_pattern h2 ht ha hp (hy b) (mem_varying.mp hb)
  obtain ⟨r, hr, hpb'⟩ := vary_pattern h2 ht hc hu (hy b) (mem_varying.mp hb')
  obtain ⟨rfl, rfl⟩ := hpb.unique hpb'
  have htu : t = u := mul_right_cancel₀ (right_ne_zero_of_mul (hq.trans_ne one_ne_zero))
    (hq.trans hr.symm)
  exact htu.symm ▸ hu

theorem profile_same (hy : ∃ b, Solid (Y.x b)) : Same (X.profile a) := by
  by_contra hn
  obtain ⟨i, t, hp⟩ := (profile_shape h2 ht ha hy).resolve_left hn
  obtain ⟨hd, b, q, hq, hb⟩ := pattern_opposite h2 ht ha hp hy
  have hx := dense_of_nonzero_profile h2 ht ha
    (hp.solid (left_ne_zero_of_mul (hq.trans_ne one_ne_zero)))
  obtain ⟨j, hj⟩ := exists_ne i
  have he (c : Idx) : X.profile c j = t := (agree_pattern h2 ht ha hp hd (hx c)).2.2 j hj
  have hh := X.profile_sum j
  simp_rw [he, five_sum h2] at hh
  exact hp.1 hh

end Rota.Field5.Two
