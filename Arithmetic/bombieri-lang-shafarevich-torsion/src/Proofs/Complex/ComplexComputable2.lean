import Mathlib

set_option autoImplicit false
namespace aux_sym_4970.AuxNs5714

def aux_sym_1009 (b : ℕ → ℕ) (k j : ℕ) : ℕ := if j % 2 = 0 then j else if j / 2 = 0 then 2 * k.unpair.2 + 1 else 2 * b k.unpair.1 + 1
theorem computable_lem_773 {α : Type} [Primcodable α] {g : α → ℕ} (h : Primrec g) : Primrec fun a => 2 * g a + 1 := Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) h)
theorem computable_lem_563 : Primrec fun k : ℕ => k.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem computable_lem_68 : Primrec fun k : ℕ => k.unpair.2 := Primrec.snd.comp Primrec.unpair
theorem computable_lem_42 {b : ℕ → ℕ} (hb : Primrec b) : Primrec₂ (aux_sym_1009 b) :=
  Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) Primrec.snd
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)) (computable_lem_773 (computable_lem_68.comp Primrec.fst))
      (computable_lem_773 (hb.comp (computable_lem_563.comp Primrec.fst))))
theorem computable_lem_496 : Primrec₂ fun k _ : ℕ => 2 * k.unpair.2 + 1 := computable_lem_773 (computable_lem_68.comp Primrec.fst)
theorem aux_lem_10008 {T : Type} {c : T → ℕ} (h : Function.Injective c) (u : ℕ → ℂ) (z : ∀ n, (¬ ∃ i, c i = n) → u n = 0) : Function.extend c (u ∘ c) 0 = u := by
  funext n
  by_cases e : ∃ i, c i = n
  · obtain ⟨i, rfl⟩ := e
    exact h.extend_apply _ _ i
  · rw [Function.extend_apply' _ _ _ e, z n e]
    rfl
end aux_sym_4970.AuxNs5714
