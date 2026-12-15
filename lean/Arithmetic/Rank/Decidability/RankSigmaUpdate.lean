import Arithmetic.Rank.Decidability.RankSigmaRender

/-!
Uniform rendering of every instruction in the simulation. Only the
load chain and the labels referring to its last cell vary with n.
-/
namespace RankUniversal.Postfix
open NCPoly Polynomial Machine Primrec
noncomputable section
variable {α : Type*} [Primcodable α] (b : Box Unit) {n i : α → ℕ}

theorem last_label (hn : Primrec n) :
    Labelled b n (fun z => old (Box.last b (n z))) :=
  nat_add.comp (const (base b)) hn

theorem wire_label (n : α → ℕ) (x : Unit ⊕ b.Reg) :
    Labelled b n (fun z => old (Box.wire b (n z) x)) := by
  cases x with
  | inl _ => exact fixed_label b n (.inr (.inl none))
  | inr r => exact fixed_label b n (.inr (.inl (some r)))

theorem body_update (n : α → ℕ) (r : b.Reg) :
    Render b n (fun z => Rule.rename old (.copy timer)
      (Rule.rename (Box.wire b (n z)) .zero (b.change r))) := by
  simp only [rename_rename]
  exact Render.rename (fun z => old ∘ Box.wire b (n z)) (wire_label b n)
    (Render.zero b n) (b.change r)

theorem fixed_update (hn : Primrec n) (v : Fixed b) :
    Render b n (fun z => (b.closed (n z)).slow.update (fixed b (n z) v)) := by
  have ht := fixed_label b n (.inr (.inr false))
  have ho := fixed_label b n (.inr (.inl (some b.answer)))
  rcases v with r| (_|a) | (_|_)
  · exact Render.rename (fun _ => clock) (fun r => fixed_label b n (.inl r))
      (Render.time b n) (Factorial.p.update r)
  · have hp := fixed_label b n (.inr (.inl none))
    exact Render.gate (Render.branch (last_label b hn) (Render.copy ht) (Render.copy hp))
      (Render.copy hp)
  · exact Render.gate (Render.branch (last_label b hn) (Render.zero b n) (body_update b n a))
      (Render.copy (fixed_label b n (.inr (.inl (some a)))))
  · exact Render.gate (Render.inc ht) (Render.copy ht)
  · exact Render.gate (Render.branch ho
      (Render.branch ho (Render.zero b n) (Render.one b n)) (Render.one b n)) (Render.one b n)

theorem chain_rule (n i : ℕ) :
    (b.closed n).slow.update (dynamic b n i) =
      gate (if min i n = 0 then .one else .copy (dynamic b n (min i n-1)))
        (.copy (dynamic b n i)) := by
  change gate (Rule.rename old (.copy timer) (b.load n (.inl (index n i)))) _ = _
  rw [Box.load]
  simp only [index]
  split
  · rfl
  · have he : (⟨min i n-1,by omega⟩ : Fin (n+1)) = index n (min i n-1) :=
      Fin.ext (min_eq_left (by omega)).symm
    rw [he]
    rfl

theorem dynamic_update (hn : Primrec n) (hi : Primrec i) :
    Render b n (fun z => (b.closed (n z)).slow.update (dynamic b (n z) (i z))) := by
  simp only [chain_rule]
  have hm := nat_min.comp hi hn
  exact Render.gate (Render.choose (Primrec.eq.comp hm (const 0)) (Render.one b n)
    (Render.copy (dynamic_label b hn (nat_sub.comp hm (const 1)))))
    (Render.copy (dynamic_label b hn hi))

end
end RankUniversal.Postfix
