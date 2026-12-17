import Proofs.General.AuxDefs26

noncomputable section

namespace aux_sym_5167.aux_sym_7037.FinsetSumNs8

variable {α : Type} [AuxNs32 α]

theorem aux_sym_121 {f : α × ℕ → ℕ} {n : α → ℕ} (hf : AuxNs5212 f) (hn : AuxNs5212 n) :
    AuxNs5212 fun a => ∑ s ∈ Finset.range (n a), f (a, s) := by
  obtain ⟨B, c, m, b⟩ := hf
  have aux_sym_1948 := AuxNs5212.of_computable_lem_20 c
  refine AuxNs5212.aux_sym_224 (g := fun a => n a * B (sz a + n a)) (by fun_prop) fun a => ?_
  refine (Finset.sum_le_card_nsmul _ _ (B (sz a + n a)) fun s hs => (b (a, s)).trans (m ?_)).trans (by simp)
  exact Nat.add_le_add_left (Finset.mem_range.1 hs).le _

theorem aux_lem_29 {f : α × ℕ → ℝ} {n : α → ℕ} (hf : AuxNs5212 f) (hn : AuxNs5212 n) :
    AuxNs5212 fun a => ∑ s ∈ Finset.range (n a), f (a, s) :=
  (aux_sym_121 hf.size hn).aux_decl_221.aux_lem_20839 fun a => (Finset.abs_sum_le_sum_abs _ _).trans (by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun s _ => aux_le_lem_5427 _)

end aux_sym_5167.aux_sym_7037.FinsetSumNs8
