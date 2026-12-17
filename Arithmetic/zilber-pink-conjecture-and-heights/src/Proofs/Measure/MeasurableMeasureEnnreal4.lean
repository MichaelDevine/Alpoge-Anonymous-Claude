module
public import Proofs.Measure.MeasureEnnreal2

@[expose] public section

noncomputable section
namespace aux_sym_9833.AuxNs38

open MeasureTheory Set
open scoped ENNReal

theorem measurable_lem_59 {m : ℝ} (hm : 0 < m) (μ : ℝ) : Measurable fun c : ℝ => depth m c μ :=
  (aux_lem_27580 hm μ).measurable

end aux_sym_9833.AuxNs38
