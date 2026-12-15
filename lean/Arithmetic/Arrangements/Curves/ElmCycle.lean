import Arithmetic.Arrangements.Curves.ElmGeneric

/-! A finite path changes the auxiliary point by the sum of the
marked points. A closed path cancels out of the exact-sequence order. -/
noncomputable section
namespace Elm.Shorter
open Orbit Filter Affine
variable {K : Type} [Field K] [Cubic K] [dk : DecidableEq K] {t : Dot K}

def port (P : Pt K) : Cls K := by
  classical
  exact if h : ∃ p : Dot K, p.pt = P then cl (N h.choose.flip 5) else 0

omit [DecidableEq K] in
theorem port_at (p : Dot K) : port p.pt = cl (N p.flip 5) := by
  classical
  have h : ∃ q : Dot K, q.pt = p.pt := ⟨p,rfl⟩
  unfold port
  rw [dif_pos h]
  have same {u v : Dot K} (he : u.pt = v.pt) : u = v := by
    rw [pt_eq] at he
    cases u
    cases v
    simp_all only
  rw [same h.choose_spec]

theorem move (hy : t.y ≠ 0) : ∀ᶠ P : Pt K in cofinite,
    Pre (cl (A t) + port P) (cl (B K) + port (P-t.pt)) := by
  filter_upwards [generic hy] with P h
  obtain ⟨p,q,rfl,he,r⟩ := h
  have hp : p.pt-t.pt = q.flip.pt := by rw [neg_pt,he,neg_sub]
  rw [hp,port_at,port_at,flip_flip]
  have f := (Pre.split (first r)).add (Pre.refl (cl (N p.flip 5)))
  have s := (Pre.split (second p r.np)).add (Pre.refl (cl (N q 5)))
  rw [cl_both] at s
  rw [add_right_comm (cl (N p 3))] at f
  exact f.trans s

omit [Cubic K] [DecidableEq K] in
theorem concatenate {a b c d u v w : Cls K}
    (h : Pre (a+u) (b+v)) (g : Pre (c+v) (d+w)) : Pre (a+c+u) (b+d+w) := by
  have e := h.add g
  apply Pre.cancel (c:=v)
  convert e using 1 <;> abel

abbrev total (l : List (Dot K)) := (l.map Dot.pt).sum
abbrev many (l : List (Dot K)) := (l.map (fun p => cl (A p))).sum

theorem walk (l : List (Dot K)) (hl : ∀ p ∈ l, p.y ≠ 0) : ∀ᶠ P : Pt K in cofinite,
    Pre (many l + port P) (l.length • cl (B K) + port (P-total l)) := by
  induction l with
  | nil => simpa only [total,many,List.map_nil,List.sum_nil,List.length_nil,zero_smul,
      sub_zero] using (Eventually.of_forall (f:=cofinite) fun P : Pt K => Pre.refl (0 + port P))
  | cons p l ih =>
    have h := (Equiv.subRight p.pt).injective.tendsto_cofinite.eventually
      (ih (fun q hq => hl q (List.mem_cons_of_mem p hq)))
    filter_upwards [move (hl p List.mem_cons_self),h] with P hp hq
    have e := concatenate hp hq
    simp only [total,many,List.map_cons,List.sum_cons,List.length_cons,succ_nsmul,
      sub_add_eq_sub_sub]
    rw [add_comm (l.length • cl (B K))]
    exact e

theorem closed_path [Infinite (Pt K)] (l : List (Dot K))
    (hl : ∀ p ∈ l, p.y ≠ 0) (he : total l = 0) :
    Pre (many l) (l.length • cl (B K)) := by
  obtain ⟨P,h⟩ := (walk l hl).exists
  rw [he,sub_zero] at h
  exact h.cancel

theorem multiple [Infinite (Pt K)] (hy : t.y ≠ 0) {n : ℕ} (he : n • t.pt = 0) :
    Pre (n • cl (A t)) (n • cl (B K)) := by
  have h := closed_path (List.replicate n t)
    (by intro p hp; exact (List.mem_replicate.mp hp).2.symm ▸ hy)
    (by simp [total,he])
  simpa [many] using h

omit [Cubic K] [DecidableEq K] in
theorem forces {A B : Rep K} (X : Rep K) {k : ℕ} (hk : 0 < k)
    (hp : Pre (k • cl A) (k • cl B)) : h A X ≤ h B X := by
  obtain ⟨D,M,L,z,⟨S⟩,hm,hl⟩ := hp
  obtain ⟨Z,rfl⟩ := exists_rep z
  rw [← copies_cl,←cl_both,cl_eq] at hm
  rw [← copies_cl,cl_eq] at hl
  have hh := h_bound S X
  rw [h_iso X hm,h_iso X hl,h_both,copies_h,copies_h] at hh
  exact Nat.le_of_mul_le_mul_left (by omega : k * h A X ≤ k * h B X) hk

theorem ordered [Infinite (Pt K)] (hy : t.y ≠ 0) : Orders t := by
  by_cases hs : IsOfFinAddOrder t.pt
  · obtain ⟨n,hn,he⟩ := hs.exists_nsmul_eq_zero
    exact fun X => forces X hn (multiple hy he)
  · apply order
    intro d
    cases Subsingleton.elim dk d
    exact hs

theorem criterion [Infinite (Pt K)] (hy : t.y ≠ 0) (n : ℕ) :
    Pre (n • cl (A t)) (n • cl (B K)) ↔ n • t.pt = 0 :=
  ⟨necessary hy (ordered hy) (ordered (by rw [flip_y]; exact neg_ne_zero.mpr hy)),multiple hy⟩

end Elm.Shorter
