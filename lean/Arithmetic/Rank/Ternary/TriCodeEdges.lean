import Arithmetic.Rank.Ternary.TriCodeGraph

/-! Every listed ban, and only such a ban, appears in the three-axis graph. -/
namespace RankUniversal.Graphs.Three
open RankGap.Ternary RankGap.Graph922

variable {Γ E : Type*} (f : Γ → ℕ) (g : E → ℕ) (D : Circuit Γ E)

theorem gate_edges (i : E) :
    gateArcs (g i,code f (D i)) =
    [(name f g (.primary i),name f g (.reader1 (D i).first)),
     (name f g (.primary i),name f g (.reader2 (D i).second)),
     (name f g (.calibrate i),name f g (.reader1 (D i).calFirst)),
     (name f g (.calibrate i),name f g (.reader2 (D i).calSecond)),
     (name f g (.calibrate i),name f g (.column i)),
     (name f g (.primary i),name f g (.column i))] ++
      (if (D i).op = .mul then [(p 0,(6,g i)),(c 0 2,(6,g i))] else [(r 2 1,(6,g i))]) := by
  cases h : (D i).op <;>
    simp only [gateArcs,code,Gate.first,Gate.second,Gate.calFirst,Gate.calSecond,h] <;> rfl

def Valid (z : Arc) : Prop :=
  ∃ x y, Ban D x y ∧ (name f g x,name f g y) = z

theorem atom_sound (x : Atom Γ) {z : Arc} (hz : z ∈ atomArcs (atom f x)) : Valid f g D z := by
  simp only [atomArcs,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,.equal12 x,rfl⟩
  · exact ⟨_,_,.equal21 x,rfl⟩
  · exact ⟨_,_,.blank1 x,rfl⟩
  · exact ⟨_,_,.blank2 x,rfl⟩
  · exact ⟨_,_,.free1 x,rfl⟩
  · exact ⟨_,_,.free2 x,rfl⟩
  · exact ⟨_,_,.read1 x,rfl⟩
  · exact ⟨_,_,.read2 x,rfl⟩

theorem gate_sound (i : E) {z : Arc} (hz : z ∈ gateArcs (g i,code f (D i))) :
    Valid f g D z := by
  rw [gate_edges,List.mem_append] at hz
  rcases hz with hz|hz
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,_,.main1 i,rfl⟩
    · exact ⟨_,_,.main2 i,rfl⟩
    · exact ⟨_,_,.cal1 i,rfl⟩
    · exact ⟨_,_,.cal2 i,rfl⟩
    · exact ⟨_,_,.calibrate i,rfl⟩
    · exact ⟨_,_,.check i,rfl⟩
  · cases he : (D i).op with
    | add =>
      simp [he] at hz
      exact ⟨_,_,.plus i he,hz.symm⟩
    | mul =>
      simp [he] at hz
      rcases hz with rfl|rfl
      · exact ⟨_,_,.timesBlank i he,rfl⟩
      · exact ⟨_,_,.timesFree i he,rfl⟩

variable {L : Program} (ha : Lists (atoms L) (atom f))
    (ht : Lists L (fun i => (g i,code f (D i))))
include ha ht

theorem sound {z : Arc} (hz : z ∈ arcs L) : Valid f g D z := by
  rw [arcs,List.mem_append,List.mem_append,List.mem_append,flat_iff ha,flat_iff ht] at hz
  rcases hz with h|h|⟨x,h⟩|⟨i,h⟩
  · obtain ⟨⟨s,t⟩,hs,rfl⟩ := List.mem_map.mp h
    exact ⟨_,_,.frame s t (List.mem_filter.mp hs).2,rfl⟩
  · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact ⟨_,_,.pinZero,rfl⟩
    · exact ⟨_,_,.pinOne,rfl⟩
  · exact atom_sound f g D x h
  · exact gate_sound f g D i h

theorem complete {x y : RankGap.Ternary.Node Γ E} (b : Ban D x y) :
    (name f g x,name f g y) ∈ arcs L := by
  rw [arcs,List.mem_append,List.mem_append,List.mem_append,flat_iff ha,flat_iff ht]
  cases b with
  | frame s t h =>
    exact .inl (List.mem_map.mpr ⟨(s,t),List.mem_filter.mpr ⟨in_enum _,h⟩,rfl⟩)
  | pinZero | pinOne => exact .inr (.inl (by simp [pins,name,p,c,atom]))
  | equal12 x | equal21 x | blank1 x | blank2 x | free1 x | free2 x | read1 x | read2 x =>
    exact .inr (.inr (.inl ⟨x,by simp [atomArcs,name,p,c]⟩))
  | main1 i | main2 i | cal1 i | cal2 i | calibrate i | check i =>
    exact .inr (.inr (.inr ⟨i,by rw [gate_edges]; simp⟩))
  | plus i h | timesBlank i h | timesFree i h =>
    exact .inr (.inr (.inr ⟨i,by rw [gate_edges]; simp [h,name,p,r,c]⟩))

theorem edge_iff (hf : Function.Injective f) (hg : Function.Injective g)
    (x y : RankGap.Ternary.Node Γ E) :
    adj L (name f g x) (name f g y) = true ↔ (RankGap.Ternary.graph D).Adj x y := by
  have inj := name_inj f g hf hg
  have hb (a b : RankGap.Ternary.Node Γ E) :
      (name f g a,name f g b) ∈ arcs L ↔ Ban D a b := by
    refine ⟨fun z => ?_,complete f g D ha ht⟩
    obtain ⟨u,v,huv,e⟩ := sound f g D ha ht z
    exact (inj (Prod.mk.inj e).1) ▸ (inj (Prod.mk.inj e).2) ▸ huv
  rw [adj,decide_eq_true_eq,ne_eq,inj.eq_iff]
  simp only [hb,RankGap.Ternary.graph,ne_eq]

end RankUniversal.Graphs.Three
