import Proofs.ConvexMeasure.CoreArithmeticNs2522ConvexMeasureLe
import Proofs.CombinatoricsGraph.CoreArithmeticNs2522ExpLe586
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticLePart3
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatIdPart2

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix Complex

theorem card_lt_lem_10 (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (coreArithmeticDef_1530 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (coreArithmeticDef_1530 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [coreArithmeticDef_1530, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have matrixLinearDef_936 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem matrix_abs_prop_lem (g : ℕ) : CombinatoricsGraphNs850 (coreArithmeticDef_1530 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | CombinatoricsGraphNs10 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = matrixSumMatrixDef_2 Ω := by simp [trace, matrixSumMatrixDef_2]
  refine ⟨fun Ω h => h.absDef_314, fun Ω h => witt_subspace_prop_of_prime_spectrum_ideal_lem h, fun Ω h x => ?_, fun r =>
    ⟨_, compact_abs_le_lem_2 g r, fun Ω h => h.1.absDef_314, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.norm_exists_lem_194 le_rfl, ⟨1 / (2 * (coreArithmeticDef_1530 g : ℝ) ^ g), _, _, _, ?_,
      card_lt_lem_10 g, fun Ω h => ⟨fun a => ?_, core_arithmetic_eq_lem_118 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.exp_norm_le_lem_34 ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z IsConvexMeasureExistsPred82 k => h.combinatorics_graph_eq_zero_of_has_deriv_lem_2 le_rfl IsConvexMeasureExistsPred82 k⟩
  · have := h.InjSurjStruct x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [matrixMatrixDef_162, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold coreArithmeticDef_1530
    positivity
  · refine (h.exp_norm_le_lem_8 le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold coreArithmeticDef_1530; positivity)]

theorem core_arithmetic_le_lem_82 : MatrixLinearNs112 :=
  ⟨coreArithmeticDef_1530, fun g => 4 * (g + 1).factorial, by unfold coreArithmeticDef_1530; fun_prop, by fun_prop, fun g =>
    ⟨by unfold coreArithmeticDef_1530; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, matrix_abs_prop_lem g⟩⟩

end CoreArithmeticNs2522
