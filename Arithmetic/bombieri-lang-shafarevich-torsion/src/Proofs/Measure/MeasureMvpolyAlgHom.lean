import Proofs.General.AuxDefs4
import Proofs.Measure.MeasurableMeasureIntegralEq11
set_option autoImplicit false

noncomputable section
open MeasureTheory Topology MvPolynomial

namespace aux_sym_7646

theorem aux_lem_20129 : AuxStruct3 → AuxNs2278 → AuxNs3220 → derivationMvpolyMatrixDef → AuxNs6670 := by
  intro _ aux_sym_8827 null aux_sym_2417 k L ι _ _ _ _ _ _ B _ z D g fg tb du aux_sym_5923
  by_cases aux_sym_6713 : g = 0
  · exact ⟨0, fun V Θ _ => by simp [aux_sym_6713]⟩
  obtain ⟨Δ, q, m, u, a, R, h_step_1397, cd, fr⟩ := aux_sym_2417 k L ι B z D g fg tb du aux_sym_5923 aux_sym_6713
  refine MeasurableMeasureNs91.aux_decl_21 z g (aeval z Δ) u a R (fun w => eval w (map (algebraMap k ℂ) Δ)) (fun φ => ?_) (fun W U => aux_sym_8827 ι W U _ m) (fun U => null ι U _ fun e =>
    h_step_1397 (map_injective _ (algebraMap k ℂ).injective (e.trans (map_zero _).symm))) cd fr
  exact (eval_map _ _ _).trans (comp_aeval_apply z φ Δ).symm

end aux_sym_7646
