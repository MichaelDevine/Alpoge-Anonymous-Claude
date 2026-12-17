import Proofs.General.AuxLemmas407
import Proofs.Measure.MeasureIntegralComplex3

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace aux_sym_5167.AuxNs5459.MeasureComplexNs5

theorem le_of_complex_dist_lem_5 (hL : matrixComplexAnalyticDef_2) (hG : integralComplexDistDef) (h_step_28269 : sum_aux_7) {N : ℕ} {X : ℂ → AuxStruct22 N}
    (hX : AnalyticOnNhd ℂ X (closedBall 0 1)) (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, X z ≠ 0)
    (h1 : ∀ z ∈ sphere (0 : ℂ) 1, aux_sym_1914 (X z) = 1) : ∀ z ∈ closedBall (0 : ℂ) 1, aux_sym_1914 (X z) ≤ 1 := by
  have hpos : ∀ y : AuxStruct22 N, y ≠ 0 → 0 < aux_sym_1914 y := by
    intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hi) 2)
      (Finset.single_le_sum (f := fun j => ‖y j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have aux_sym_5417 : ∀ y : AuxStruct22 N, y ≠ 0 → ContDiffAt ℝ 2 (fun w : AuxStruct22 N => Real.log (aux_sym_1914 w)) y := by
    intro y hy
    have hn : ContDiff ℝ 2 (aux_sym_1914 : AuxStruct22 N → ℝ) := by
      unfold aux_sym_1914
      exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)
    exact (Real.contDiffAt_log.mpr (hpos y hy).ne').comp y hn.contDiffAt
  have hu : ∀ z ∈ closedBall (0 : ℂ) 1, ContDiffAt ℝ 2 (fun t => Real.log (aux_sym_1914 (X t))) z := by
    intro z hz
    exact (aux_sym_5417 (X z) (h0 z hz)).comp z ((hX z hz).restrictScalars.contDiffAt)
  have h_step_2902 : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ aux_sym_3547 (fun t => Real.log (aux_sym_1914 (X t))) z 1 := by
    intro z hz
    have hz' := ball_subset_closedBall hz
    have h := hL.2.1 ℂ (AuxStruct22 N) (fun w => Real.log (aux_sym_1914 w)) X z 1 (aux_sym_5417 (X z) (h0 z hz')) (hX z hz')
    rw [show (fun t => Real.log (aux_sym_1914 (X t))) = (fun w => Real.log (aux_sym_1914 w)) ∘ X from rfl, h]
    have hg := ((h_step_28269 N 0).2 (X z) (h0 z hz')).2 (fderiv ℂ X z 1)
    rw [hg.1]
    exact hg.2.1
  have hM : ∀ z ∈ sphere (0 : ℂ) 1, Real.log (aux_sym_1914 (X z)) ≤ 0 := by
    intro z hz
    rw [h1 z hz, Real.log_one]
  intro z hz
  have h := MeasureIntegralNs37.complex_dist_le_lem_3 hL hG hu h_step_2902 hM z hz
  by_contra hc
  exact absurd h (not_le.mpr (Real.log_pos (not_le.mp hc)))

end aux_sym_5167.AuxNs5459.MeasureComplexNs5
