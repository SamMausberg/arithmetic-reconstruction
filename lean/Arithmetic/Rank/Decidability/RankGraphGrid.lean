import Arithmetic.Rank.Decidability.RankGraphTreePrim
import Mathlib.Data.List.FinRange

/-!
Enumerate the rectangular grid, all the nodes in its expression forests,
and the recovery coefficient. These computations include empty grids.
-/
namespace RankUniversal.Graphs.Front
open Primrec Postfix NCPoly
noncomputable section

def pairs (m n : ℕ) : List (ℕ × ℕ) :=
  (List.range m).flatMap fun i => (List.range n).map fun j => (i,j)

def coords (s : Instance) := pairs s.2.1 s.2.2.1
def forest (s : Instance) := (coords s).flatMap fun p => (entry s p.1 p.2).2.2

def bound (s : Instance) :=
  ((List.range s.2.1).map fun i =>
    ((List.range s.2.2.1).map fun j => (entry s i j).2.1 + 1 + s.2.1).sum).sum

theorem range_iff {α : Type*} {n : ℕ} {f : ℕ → α} {z : α} :
    z ∈ (List.range n).map f ↔ ∃ i : Fin n, f i = z := by
  simp only [List.mem_map,List.mem_range]
  exact ⟨fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩,fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩⟩

theorem pairs_iff {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ pairs m n ↔ ∃ (i : Fin m) (j : Fin n), (i.val,j.val) = p := by
  simp only [pairs,List.mem_flatMap,List.mem_range,range_iff]
  exact ⟨fun ⟨i,h,j,hj⟩ => ⟨⟨i,h⟩,j,hj⟩,fun ⟨i,j,h⟩ => ⟨i,i.isLt,j,h⟩⟩

theorem pairs_map {α : Type*} {m n : ℕ} {f : ℕ × ℕ → α} {z : α} :
    z ∈ (pairs m n).map f ↔ ∃ (i : Fin m) (j : Fin n), f (i.val,j.val) = z := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p,h,rfl⟩
    obtain ⟨i,j,rfl⟩ := pairs_iff.mp h
    exact ⟨i,j,rfl⟩
  · rintro ⟨i,j,h⟩
    exact ⟨_,pairs_iff.mpr ⟨i,j,rfl⟩,h⟩

theorem forest_iff (s : Instance) (z : Named) :
    z ∈ forest s ↔ ∃ p ∈ nodes (matrix s), arith p = z := by
  simp only [forest,coords,List.mem_flatMap,nodes,Finset.mem_biUnion,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨i,j,rfl⟩ := pairs_iff.mp hq
    rw [entry_eq] at h
    obtain ⟨p,hp,hz⟩ := (visit_iff _ _).mp h
    exact ⟨p,⟨i,j,hp⟩,hz⟩
  · rintro ⟨p,⟨i,j,hp⟩,rfl⟩
    refine ⟨(i.val,j.val),pairs_iff.mpr ⟨i,j,rfl⟩,?_⟩
    rw [entry_eq]
    exact (visit_iff _ _).mpr ⟨p,hp,rfl⟩

theorem forest_names (s : Instance) (z : ℕ) :
    z ∈ (forest s).map Prod.fst ↔ ∃ p ∈ nodes (matrix s), wireName (key p) = z := by
  simp only [List.mem_map,forest_iff]
  constructor
  · rintro ⟨_,⟨p,hp,rfl⟩,rfl⟩
    exact ⟨p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    exact ⟨_,⟨p,hp,rfl⟩,rfl⟩

theorem sum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  rw [←List.map_coe_finRange m,List.map_map,←List.ofFn_eq_map,List.sum_ofFn]
  rfl

theorem bound_eq (s : Instance) : bound s = overhead (matrix s) := by
  simp only [bound,overhead,sum_range,entry_eq,report,Fintype.card_fin]

theorem pairs_prim : Primrec₂ pairs :=
  Primrec₂.mk (list_flatMap (g := fun p i => (List.range p.2).map (fun j => (i,j)))
    (list_range.comp fst) (Primrec₂.mk
    (list_map (list_range.comp (snd.comp fst)) (Primrec₂.mk ((snd.comp fst).pair snd)))))

theorem rows_prim : Primrec (fun s : Instance => s.2.1) := fst.comp snd

theorem cols_prim : Primrec (fun s : Instance => s.2.2.1) := fst.comp (snd.comp snd)

theorem coords_prim : Primrec coords := pairs_prim.comp rows_prim cols_prim

theorem forest_prim : Primrec forest :=
  list_flatMap coords_prim (Primrec₂.mk
    (snd.comp (snd.comp (entry_prim fst (fst.comp snd) (snd.comp snd)))))

theorem sum_prim : Primrec (fun l : List ℕ => l.sum) := by
  have h : Primrec (fun l : List ℕ => l.foldr (· + ·) 0) :=
    list_foldr (h := fun _ p => p.1 + p.2) Primrec.id (const 0) (Primrec₂.mk (nat_add.comp (fst.comp snd) (snd.comp snd)))
  exact h.of_eq (fun l => by induction l <;> simp [ *])

set_option maxHeartbeats 800000 in
theorem bound_prim : Primrec bound :=
  sum_prim.comp (list_map (list_range.comp rows_prim) (Primrec₂.mk
    (sum_prim.comp (list_map (list_range.comp (cols_prim.comp fst)) (Primrec₂.mk
      (nat_add.comp (nat_add.comp (fst.comp (snd.comp
        (entry_prim (fst.comp fst) (snd.comp fst) snd))) (const 1))
        (rows_prim.comp (fst.comp fst))))))))

end
end RankUniversal.Graphs.Front
