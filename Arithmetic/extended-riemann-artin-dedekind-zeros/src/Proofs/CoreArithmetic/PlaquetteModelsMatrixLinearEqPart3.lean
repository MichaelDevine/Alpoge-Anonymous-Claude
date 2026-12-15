module
public import Proofs.TensorLiouville.PlaquetteModelsCoreArithmeticNs1946
import Proofs.TensorLiouville.PlaquetteModelsMvpolyPolyEqPart2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

theorem matrix_linear_eq_lem_4018 (h : SubexponentialPlaquetteApprox) (x : ℕ) : ∃ n₀ β K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C → 32 * (x + 1) * (C + β) ≤ C' →
    n₀ * (C + C') ^ 3 ≤ n → ∃ φ, IsAbsLePred90 x K C C' β n φ := by
  obtain ⟨n₁, β, hR⟩ := h (6 * (x + 1)) (by positivity)
  obtain ⟨b₀, hb₀⟩ := @core_arithmetic_exists_lem_672 Val.witt_subspace_exists_lem_2 (12 * (x + 1) * β) 1
  refine ⟨n₁ + 6 * (x + 1) * (b₀ + 11), β, 8 * (48 * 10 ^ 6 * (x + 1) * (x + 6) ^ 3) + 6 * (x + 1),
    by positivity, fun C C' n hC hC' hn => ?_⟩
  have val_fld_5610 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have h_step_hyp_36490 : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hn₀ : (n₁ + 6 * (x + 1) * (b₀ + 11)) ≤ n := le_trans (Nat.le_mul_of_pos_right _ h_step_hyp_36490) hn
  obtain ⟨B, hG, hB⟩ := tensor_liouville_prop_lem_80 (I := fun y : Fin 4 → Fin (2 ^ n) => y 0 = y 2 ∧ y 1 = y 3)
    (hR C C' n hC val_fld_5610 (le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hn)) (by rw [add_mul])
  have hr : 0 < 6 * (x + 1) := by positivity
  have hb : b₀ + 11 ≤ n / (6 * (x + 1)) := (Nat.le_div_iff_mul_le hr).2 (by nlinarith)
  have hlt := Nat.lt_mul_div_succ n hr
  have h_step_hyp_20410 : n ≤ 12 * (x + 1) * (n / (6 * (x + 1))) := by
    have := Nat.mul_le_mul_left (6 * (x + 1)) (show n / (6 * (x + 1)) + 1 ≤ 2 * (n / (6 * (x + 1))) by omega)
    linarith
  have h_le_hyp_8284 : β * n ≤ 12 * (x + 1) * β * (n / (6 * (x + 1))) :=
    (Nat.mul_le_mul_left β h_step_hyp_20410).trans_eq (by ring)
  have h2 := hb₀ (n / (6 * (x + 1))) (by omega)
  rw [pow_one] at h2
  refine TensorLiouvilleNs94.tensor_liouville_prop_lem_66 hG hB hC hC' (by omega) (Nat.mul_div_le n _) ?_ rfl
  simp only [ComplexAnalyticNs18, Fintype.card_sum, Fintype.card_fin, Fintype.card_option, Fintype.card_prod]
  rw [pow_add]
  omega

end
end PlacedTensorLiouville.PlaquetteModels
