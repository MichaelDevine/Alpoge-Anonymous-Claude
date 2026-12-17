import Proofs.General.AuxLemmas649
import Proofs.Measure.MeasureMvpolyMatrixNe2
import Proofs.Measure.MeasureMvpolyMatrixEq11
import Proofs.Measure.MeasureMatrixComplexLe
import Proofs.Measure.MeasureMatrixComplex9

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

private lemma aux_le_lem_8516 {a κ q f l b : ℝ} (hf : 0 ≤ f) (hq : |q| ≤ b * f) (hl : |l| ≤ b * f) :
    |a * q - κ * f + l| ≤ (|b| + |a| * |b| + |κ|) * f := by
  have hb : b * f ≤ |b| * f := mul_le_mul_of_nonneg_right (le_abs_self b) hf
  have h1 : |a * q| ≤ |a| * (|b| * f) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hq.trans hb) (abs_nonneg a)
  have h2 : |κ * f| = |κ| * f := by rw [abs_mul, abs_of_nonneg hf]
  calc |a * q - κ * f + l| ≤ |a * q| + |κ * f| + |l| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ |a| * (|b| * f) + |κ| * f + |b| * f := by rw [h2]; linarith
    _ = _ := by ring

theorem aux_lem_28007 : auxDef_11177 := by
  intro hL hG h_step_28269 h_step_41740 N n C δ φ hφ
  refine ⟨⟨fun y => MeasureMatrixNs46.aux_sym_382 fun V => C.aux_sym_198 δ φ y V, ?_, fun y hy => ?_⟩, ?_, fun X c z hX hc hB =>
    MeasureMvpolyNs12.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X c z hX hc hB, fun X c hX hc hB => ?_⟩
  · refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun k => ?_
    have h := fun V => MeasureMatrixNs46.continuous_lem_203 C δ hφ V
    unfold MeasureMatrixNs46.aux_sym_382
    fun_prop (disch := assumption)
  · obtain ⟨A, hA, aux_sym_4336⟩ := MeasureMatrixNs46.matrix_complex_eq_lem_20 hL h_step_28269 C δ hφ hy
    have hq : Matrix.of (MeasureMatrixNs46.aux_sym_382 fun V => C.aux_sym_198 δ φ y V) = A := by
      rw [← MeasureMatrixNs46.matrix_eq_of_complex_lem_11 hA]; congr 2; funext V; exact aux_sym_4336 V
    refine ⟨?_, fun V => ?_⟩
    · show (Matrix.of (MeasureMatrixNs46.aux_sym_382 fun V => C.aux_sym_198 δ φ y V)).IsHermitian
      rw [hq]; exact hA
    · show C.aux_sym_198 δ φ y V = aux_sym_1413 (Matrix.of (MeasureMatrixNs46.aux_sym_382 fun V => C.aux_sym_198 δ φ y V)) V
      rw [hq, aux_sym_4336]
  · obtain ⟨b, hb⟩ := MeasureMatrixNs19.aux_sym_385 hL h_step_28269 h_step_41740 C hφ
    set κ : ℝ := ((n : ℝ) + 1) * ((C.k : ℝ) + 1) - δ
    have h_step_51704 : b ≤ |b| + |1 + δ| * |b| + |κ| := by
      nlinarith [abs_nonneg (1 + δ), abs_nonneg b, abs_nonneg κ, le_abs_self b,
        mul_nonneg (abs_nonneg (1 + δ)) (abs_nonneg b)]
    refine ⟨|b| + |1 + δ| * |b| + |κ|, fun y hy => ?_⟩
    obtain ⟨h_step_17733, hV⟩ := hb y hy
    refine ⟨h_step_17733.trans h_step_51704, fun V => ⟨?_, ?_, fun c a hc => MeasureMatrixNs19.eq_of_complex_lem_625 hL h_step_28269 C δ hφ hy V hc a⟩⟩
    · have hf : 0 ≤ aux_decl_566 y V := (((h_step_28269 N 0).2 y hy.1).2 V).2.1
      exact aux_le_lem_8516 hf (hV V).1 (hV V).2
    · have hf : 0 ≤ aux_decl_566 y V := (((h_step_28269 N 0).2 y hy.1).2 V).2.1
      exact (hV V).2.trans (mul_le_mul_of_nonneg_right h_step_51704 hf)
  · have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => C.aux_sym_1459 δ φ (X t) (c t)) z := fun z hz =>
      (MeasureMvpolyNs12.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X c z (hX z hz) (hc z hz)
        (MeasureMvpolyNs22.eventually_nhds_of_complex_lem_6 h_step_28269 C.toPair hX hc hB hz)).1
    rw [hG.1 _ hu, aux_sym_1527.integralComplexDerivDef_2]
    refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz' : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
    rw [(MeasureMvpolyNs12.deriv_eq_of_complex_analytic_lem_5 hL h_step_28269 C δ hφ X c z (hX z hz') (hc z hz')
        (MeasureMvpolyNs22.eventually_nhds_of_complex_lem_6 h_step_28269 C.toPair hX hc hB hz')).2]

end aux_sym_5167.AuxNs5459.AuxNs376
