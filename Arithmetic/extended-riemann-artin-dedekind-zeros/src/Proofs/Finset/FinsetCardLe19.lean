module
public import Proofs.Finset.FinsetCardSum6
import Proofs.Scheme.SchemeLogFinset

@[expose] public section

namespace aux_sym_4249.AuxNs385
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem aux_lem_9507 (h : auxDef_7339) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, auxDef_6598 x K C C' β n φ := by
  obtain ⟨n₁, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := @aux_le_lem_5087 Val.aux_sym_209 (12 * (x + 1) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn => ?_⟩
  have aux_sym_9197 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have h_step_32201 : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn₀ : (n₁ + 6 * (x + 1) * (b₀ + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ h_step_32201) hn
  obtain ⟨B, hG, hB⟩ := scheme_exists_lem_2 (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC aux_sym_9197 (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by rw [add_mul])
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have h_step_18057 : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    have := Nat.mul_le_mul_left (6 * (x + 1)) (show n / (6 * (x + 1)) + 1 ≤ 2 * (n / (6 * (x + 1))) by omega)
    linarith
  have h_step_29713 : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    (Nat.mul_le_mul_left β h_step_18057).trans_eq (by ring)
  have h2 := hb₀ (n / (6 * (x + 1))) (by omega)
  rw [pow_one] at h2
  refine aux_sym_3956.exists_of_scheme_card_lem hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp only [AuxStruct50, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
  rw [pow_add]
  omega

end
end aux_sym_4249.AuxNs385
