module
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureMatrixDet14
public import Proofs.Measure.MeasurableMeasureIntegralEq38
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem dist_le_lem_341 (w : aux_sym_9833.AuxNs1686) (y : w.A.M.F) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → dist y (aux_sym_10033.aux_decl_664 R y) ≤ 2 := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (aux_sym_1256.tendsto_nhds_lem_256 y) 1 one_pos
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  have h2 := AuxNs4126.dist_le_lem_110 (aux_eq_lem_4943 w.A) R y
  rw [dist_comm] at h1
  linarith

end aux_sym_10207.AuxNs124.AuxNs3147
