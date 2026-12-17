import Proofs.Measure.MeasureMatrixDetLe4
import Proofs.Matrix.MatrixDetComplexLe9
import Proofs.Matrix.MatrixComplexDerivLe14
import Proofs.Matrix.MatrixComplexNorm24
import Proofs.Computability.PrimeComputableFinset2

namespace AuxNs4304

open AuxNs2092.K Matrix Complex

theorem card_lem_28 (g : ℕ) : 4 ^ Fintype.card (Fin g) * (4 * Real.pi * (g + 1) * g ^ 2 / (aux_sym_5756 g : ℝ) ^ 2) <
    Real.pi / (32 * (g + 1).factorial) := by
  have k : (g + 1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.self_le_factorial (g + 1)
  have e : (aux_sym_5756 g : ℝ) ^ 2 = 4 ^ g * (256 * (g + 2) ^ 2 * (g + 1).factorial ^ 2) := by
    rw [aux_sym_5756, Nat.factorial_succ (g + 1), show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    push_cast
    ring
  have p := Real.pi_pos
  rw [e, Fintype.card_fin, ← mul_div_assoc, mul_div_mul_left _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  generalize ((g + 1).factorial : ℝ) = K at k
  have aux_sym_6713 : (0 : ℝ) ≤ g := by positivity
  have K0 : 0 < K := by linarith
  calc 4 * Real.pi * (g + 1) * g ^ 2 * (32 * K) ≤ 4 * Real.pi * K * (g + 2) ^ 2 * (32 * K) := by
        gcongr
        linarith
    _ < _ := by nlinarith [show 0 < Real.pi * ((g + 2) ^ 2 * K ^ 2) by positivity]

theorem matrix_complex_lem_24 (g : ℕ) : AuxNs5445 (aux_sym_5756 g) (4 * (g + 1).factorial)
    {Ω : Matrix (Fin g) (Fin g) ℂ | AuxNs143 Ω} := by
  have tr (Ω : Matrix (Fin g) (Fin g) ℂ) : Ω.trace.im = matrixComplexSumDef_3 Ω := by simp [trace, matrixComplexSumDef_3]
  refine ⟨fun Ω h => h.aux_sym_5808, fun Ω h => aux_lem_15611 h, fun Ω h x => ?_, fun r =>
    ⟨_, compact_le_lem_4 g r, fun Ω h => h.1.aux_sym_5808, fun Ω h k => ⟨h, tr Ω ▸ k⟩⟩,
    fun Ω h => h.norm_le_lem_257 le_rfl, ⟨1 / (2 * (aux_sym_5756 g : ℝ) ^ g), _, _, _, ?_,
      card_lem_28 g, fun Ω h => ⟨fun a => ?_, aux_decl_185 4 (1, 0), ⟨_, sub_zero _⟩,
        fun a ha => (h.norm_exp_le_lem_12 ha).trans_eq (by rw [tr, ← neg_mul])⟩⟩,
    fun Ω h c Z aux_sym_5944 k => h.eq_zero_of_complex_deriv_lem_16 le_rfl aux_sym_5944 k⟩
  · have := h.aux_sym_325 x
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    simp only [matrixComplexDef_105, sq] at this
    push_cast at this ⊢
    rw [dotProduct]
    linarith
  · unfold aux_sym_5756
    positivity
  · refine (h.norm_exp_le_lem_3 le_rfl a).imp fun I k => ?_
    rwa [tr, neg_mul, one_div, inv_mul_le_iff₀ (by unfold aux_sym_5756; positivity)]

theorem aux_decl_260 : AuxNs353 :=
  ⟨aux_sym_5756, fun g => 4 * (g + 1).factorial, by unfold aux_sym_5756; fun_prop, by fun_prop, fun g =>
    ⟨by unfold aux_sym_5756; positivity, Dvd.dvd.mul_right (pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)) _, by positivity,
      _, matrix_complex_lem_24 g⟩⟩

end AuxNs4304
