import Arithmetic.Rank.Circuits.GateBasis
import Arithmetic.Rank.Circuits.GatePrim
import Arithmetic.Rank.Decidability.RankGraphCode

/-!
# Rendering an arbitrary finitely named graph

The compiler chooses the duplicate-free list order, numbers all names
consecutively, and lists the complement of the adjacency test. A graph
indexed by an arbitrary finite type may be transported along this order.
-/
namespace RankUniversal.Graphs.Encoder

variable {β : Type*} [DecidableEq β]

def suppress (l : List β) (e : β → β → Bool) : List (ℕ × ℕ) :=
  ((l ×ˢ l).filter (fun p => !e p.1 p.2)).map fun p => (l.idxOf p.1,l.idxOf p.2)

def render (l : List β) (e : β → β → Bool) : GraphInput :=
  (l.dedup.length,suppress l.dedup e)

section
open Primrec

theorem render_prim {α : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {e : α → β → β → Bool} (hl : Primrec l)
    (he : Primrec (fun x : α × β × β => e x.1 x.2.1 x.2.2)) :
    Primrec (fun a => render (l a) (e a)) := by
  have d := PR.dedup.comp hl
  have r := PR.filter (PR.product d d)
    (Primrec₂.mk (f := fun a p => !e a p.1 p.2) ((dom_bool Bool.not).comp he))
  exact pair (list_length.comp d)
    (list_map r (Primrec₂.mk (pair (list_idxOf.comp (fst.comp snd) (d.comp fst))
      (list_idxOf.comp (snd.comp snd) (d.comp fst)))))

end

variable {l : List β} {e : β → β → Bool}

theorem suppress_iff {x y : β} (hx : x ∈ l) (hy : y ∈ l) :
    (l.idxOf x,l.idxOf y) ∈ suppress l e ↔ ¬ e x y = true := by
  rw [suppress,List.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,h,he⟩
    obtain ⟨hm,hf⟩ := List.mem_filter.mp h
    obtain ⟨hu,hv⟩ := List.mem_product.mp hm
    have ex := (List.idxOf_inj hu hx).mp (Prod.mk.inj he).1
    have ey := (List.idxOf_inj hv hy).mp (Prod.mk.inj he).2
    subst u v
    simpa using hf
  · intro h
    exact ⟨(x,y),List.mem_filter.mpr ⟨List.mem_product.mpr ⟨hx,hy⟩,by simpa using h⟩,rfl⟩

theorem rendered_rank {α : Type*} [Fintype α] {G : SimpleGraph α} {f : α → β}
    (h : Lists l f) (inj : Function.Injective f) (he : ∀ i j, e (f i) (f j) = true ↔ G.Adj i j)
    (K : Type*) [Field K] (N : ℕ) :
    RankGap.Graph922.rankSet K G N =
      RankGap.Graph922.rankSet K (graph (render l e)) N := by
  let q := h.dedup.equiv inj (List.nodup_dedup _)
  apply RankGap.Ternary.Export.congr_rank K q
  intro i j
  rw [adjacent,ne_eq,q.injective.eq_iff]
  change G.Adj i j ↔ ¬ i = j ∧
    (l.dedup.idxOf (f i),l.dedup.idxOf (f j)) ∉ suppress l.dedup e ∧
    (l.dedup.idxOf (f j),l.dedup.idxOf (f i)) ∉ suppress l.dedup e
  simp only [suppress_iff (h.dedup.mem i) (h.dedup.mem j),
    suppress_iff (h.dedup.mem j) (h.dedup.mem i),he,not_not]
  exact ⟨fun h => ⟨h.ne,h,h.symm⟩,fun h => h.2.1⟩

end RankUniversal.Graphs.Encoder
