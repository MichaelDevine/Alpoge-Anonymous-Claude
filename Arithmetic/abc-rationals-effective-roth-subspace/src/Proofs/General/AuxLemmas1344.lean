import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureFilterLogLe2
import Proofs.Measure.MeasureFilterLog3

section

noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs4465
open aux_sym_4249

theorem aux_lem_10631 {A : aux_sym_279} (d : AuxNs273 A) {C : ℝ} (hP : (3 + 4 * √integralDef) * Real.pi ≤ C)
    (hC : 16 * 90 + 416 ≤ C) : d.aux_decl_646 C :=
  ⟨by linarith, aux_lem_23804 d hP, aux_lem_18495 d (by linarith), aux_lem_32145 d (by linarith),
    aux_lem_23701 d (by linarith), aux_lem_5667 d (by linarith), aux_lem_28470 d
                              (by linarith),
    aux_lem_10067 d hC, aux_lem_11747 d (by linarith), aux_lem_11849 d (by linarith)⟩

end aux_sym_4781.AuxNs2032.AuxNs4465
