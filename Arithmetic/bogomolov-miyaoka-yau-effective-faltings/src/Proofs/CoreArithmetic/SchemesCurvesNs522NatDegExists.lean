import Proofs.SchemesCurves.SchemesCurvesNs522CoreArithmeticEqPart2

namespace Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
namespace CoreArithmeticNs3342

theorem nat_deg_exists_lem_2 {L : Type} [Field L] (U : ValuationSubring L) {n : ℕ} {B : Fin n → L} (h : B ≠ 0) {j : Fin n}
    (hj : ∀ j', U.valuation (B j') ≤ U.valuation (B j)) : 0 < U.valuation (B j) := by
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  exact ((Valuation.pos_iff _).2 ha).trans_le (hj a)

end CoreArithmeticNs3342
open CoreArithmeticNs3342

theorem core_arithmetic_eq_lem_22894 (_h : SchemesCurvesStruct206) : CoreArithmeticNs3446 := by
  rintro L _ U n₁ n₂ k A B γ hk hB ⟨matrixLinearDef_936, i, j, hi, hj, e⟩
  have matrix_linear_eq_lem_4104 := nat_deg_exists_lem_2 U hB hj
  refine ⟨?_, ?_⟩
  · rintro γ' ⟨-, i', j', hi', hj', e'⟩
    rw [le_antisymm (hi i') (hi' i), le_antisymm (hj j') (hj' j), e] at e'
    exact (pow_left_inj₀ zero_le zero_le hk.ne').1 (mul_right_cancel₀ matrix_linear_eq_lem_4104.ne' e')
  rintro n₃ n₄ k' A' B' γ' hk' hB' ⟨h_step_hyp_38706, i', j', hi', hj', e'⟩
  have h_lt_hyp_748 := nat_deg_exists_lem_2 U hB' hj'
  have key : U.valuation (A i) ^ k' * U.valuation (B' j') ^ k ≤ U.valuation (B j) ^ k' * U.valuation (A' i') ^ k ↔
      U.valuation γ ≤ U.valuation γ' := by
    rw [e, e', mul_pow, mul_pow, ← mul_assoc, mul_le_mul_iff_left₀ (pow_pos h_lt_hyp_748 k), mul_comm,
      mul_le_mul_iff_right₀ (pow_pos matrix_linear_eq_lem_4104 k'), ← pow_mul, ← pow_mul, mul_comm k' k,
      pow_le_pow_iff_left₀ zero_le zero_le (mul_pos hk hk').ne']
  rw [← key]
  constructor
  · rintro ⟨j₀, i₀, H⟩
    obtain ⟨G, hG, h_le_hyp_10430⟩ := H i j'
    have h_step_hyp_49790 := congrArg U.valuation h_le_hyp_10430
    simp only [one_mul, map_mul, map_pow] at h_step_hyp_49790
    rw [h_step_hyp_49790]
    refine (mul_le_of_le_one_left' ((U.valuation_le_one_iff G).2 hG)).trans ?_
    exact mul_le_mul' (pow_le_pow_left' (hj j₀) _) (pow_le_pow_left' (hi' i₀) _)
  · intro H
    have p : 0 < U.valuation (B j ^ k' * A' i' ^ k) := by
      rw [map_mul, map_pow, map_pow, e']
      exact mul_pos (pow_pos matrix_linear_eq_lem_4104 _) (pow_pos (mul_pos (pow_pos ((Valuation.pos_iff _).2 h_step_hyp_38706) _) h_lt_hyp_748) _)
    refine ⟨j, i', fun a b => ⟨A a ^ k' * B' b ^ k / (B j ^ k' * A' i' ^ k), ?_, ?_⟩⟩
    · refine (U.valuation_le_one_iff _).1 ?_
      rw [map_div₀, div_le_one₀ p]
      simp only [map_mul, map_pow]
      exact (mul_le_mul' (pow_le_pow_left' (hi a) _) (pow_le_pow_left' (hj' b) _)).trans H
    · rw [one_mul, div_mul_cancel₀ _ ((Valuation.pos_iff _).1 p)]

end Arithmetic2.CoreArithmeticNs50.SchemesCurvesNs522
