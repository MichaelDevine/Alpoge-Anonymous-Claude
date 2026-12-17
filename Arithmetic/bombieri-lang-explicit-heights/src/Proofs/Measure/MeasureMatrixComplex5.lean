import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureMatrixComplexLe4
import Proofs.Measure.MeasureMatrixComplex4
import Proofs.Measure.MeasureMvpolyMatrixNe
import Proofs.Measure.MeasureMatrixComplexEq4

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459

theorem aux_lem_28007 : auxDef_11177 := by
  intro hL hG h_step_28269 h_step_41740 N n C δ φ hφ
  refine ⟨⟨fun y => MeasureMatrixNs56.aux_sym_382 fun V => C.aux_sym_198 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X B z hX hB hF =>
    MeasureMatrixNs39.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X B z hX hB hF, fun X B hX hB hF => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => MeasureMatrixNs56.continuous_lem_203 C δ hφ V
    unfold MeasureMatrixNs56.aux_sym_382
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, aux_sym_4336⟩ := MeasureMatrixNs56.matrix_complex_eq_lem_20 hL h_step_28269 C δ hφ hy
    have hq : Matrix.of (MeasureMatrixNs56.aux_sym_382 fun V => C.aux_sym_198 δ φ y V) = A := by
      rw [← MeasureMatrixNs56.matrix_eq_of_complex_lem_11 hA]; congr 2; funext V; exact aux_sym_4336 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (MeasureMatrixNs56.aux_sym_382 fun V => C.aux_sym_198 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.aux_sym_198 δ φ y V = aux_sym_1413 (Matrix.of (MeasureMatrixNs56.aux_sym_382 fun V => C.aux_sym_198 δ φ y V)) V
      rw [hq, aux_sym_4336]
  · obtain ⟨b, hb⟩ := MeasureMatrixNs33.aux_sym_385 hL h_step_28269 h_step_41740 C hφ
    have h_step_51704 : b ≤ |b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg ((n : ℝ) + 1 - δ), le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |(n : ℝ) + 1 - δ|, fun y hy => ?_⟩
    obtain ⟨h_step_17733, hV⟩ := hb y hy
    refine ⟨h_step_17733.trans h_step_51704, fun V => ⟨?_, ?_, fun c a hc => MeasureMatrixNs33.eq_of_complex_lem_625 hL h_step_28269 C δ hφ hy V hc a⟩⟩
    · obtain ⟨hK, hl⟩ := hV V
      have hf : 0 ≤ aux_decl_566 y V := (((h_step_28269 N 0).2 y hy.1).2 V).2.1
      unfold aux_sym_1527.aux_sym_198
      calc |(1 + δ) * aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V - ((n : ℝ) + 1 - δ) * aux_decl_566 y V + aux_sym_3547 φ y V|
          ≤ |1 + δ| * |aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V| + |(n : ℝ) + 1 - δ| * aux_decl_566 y V + |aux_sym_3547 φ y V| := by
            have h1 := abs_add_le ((1 + δ) * aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V - ((n : ℝ) + 1 - δ) * aux_decl_566 y V)
              (aux_sym_3547 φ y V)
            have h2 := abs_sub ((1 + δ) * aux_sym_1413 (Matrix.of (C.aux_sym_3533 y)) V) (((n : ℝ) + 1 - δ) * aux_decl_566 y V)
            rw [abs_mul, abs_mul, abs_of_nonneg hf] at h2
            linarith
        _ ≤ |1 + δ| * (b * aux_decl_566 y V) + |(n : ℝ) + 1 - δ| * aux_decl_566 y V + b * aux_decl_566 y V := by
            gcongr
        _ ≤ _ := by
            nlinarith [abs_nonneg (1 + δ), le_abs_self b, mul_nonneg (abs_nonneg (1 + δ)) hf,
              mul_le_mul_of_nonneg_left (le_abs_self b) (mul_nonneg (abs_nonneg (1 + δ)) hf)]
    · have hf : 0 ≤ aux_decl_566 y V := (((h_step_28269 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_step_51704 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => aux_sym_1459 δ φ (X t) (B t)) z := fun z hz =>
      (MeasureMatrixNs39.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X B z (hX z hz) (hB z hz)
        (MeasureMvpolyNs8.eventually_nhds_of_complex_lem_3 h_step_28269 C.toCone hX hB hF hz)).1
    rw [hG.1 _ hu, aux_sym_1527.integralComplexDerivDef_2]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(MeasureMatrixNs39.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X B z (hX z hz') (hB z hz')
        (MeasureMvpolyNs8.eventually_nhds_of_complex_lem_3 h_step_28269 C.toCone hX hB hF hz')).2]

end aux_sym_5167.AuxNs5459
