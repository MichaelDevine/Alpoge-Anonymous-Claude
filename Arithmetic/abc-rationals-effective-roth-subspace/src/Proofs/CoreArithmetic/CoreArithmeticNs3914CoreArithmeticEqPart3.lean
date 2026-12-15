import Proofs.CoreArithmetic.CoreArithmeticNs3914PrimeCoreArithmetic50Part3

noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3914
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

theorem core_arithmetic_eq_lem_24510 : IsCoreArithmeticEqPred1024 := by
  intro K n s _ _ w p
  have ok := w.ok
  have ht : (10 : ℝ) ^ 6 ≤ Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s := (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_308 le_rfl).trans ok.1
  have core_arithmetic_prop_lem_1342 : Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s ≤ s.lam := by
    simpa using ok.convex_measure_le_lem_1586 (a := 1) (by have := w.exponent; omega)
  have h_le_hyp_4776 : s.lam ≤ s.J := by simpa using ok.convex_measure_eventually_lem_4 (a := 1) (by have := K.prop_fld_234; omega)
  have matrix_eq_zero_lem_168 : 2 ≤ s.J := by linarith
  have h_le_hyp_12550 : 2 * s.J ≤ s.J ^ 10 := by
    have : s.J ≤ s.J ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have hp : s.J ^ 10 ≤ ((p.1 : ℕ) : ℝ) := p.2.1
  have h0 : 0 < Arithmetic2.ConvexMeasureBoxNs.coeff_abs_eq_zero_lem s := by linarith
  refine ⟨⟨?_, by rw [Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred]; positivity, ?_, by linarith, by linarith⟩, rfl, ht,
    (Arithmetic2.ConvexMeasureBoxNs.convex_measure_le_lem_1296 (n : ℝ)).trans ok.1, ok.convex_measure_le_lem_1586 w.exponent⟩
  · exact_mod_cast (show (7 : ℝ) ≤ ((p.1 : ℕ) : ℝ) by linarith)
  · rw [Arithmetic2.ConvexMeasureBoxNs.IsConvexMeasureLePred, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
    nlinarith

end Arithmetic2.E.CoreArithmeticNs3914
