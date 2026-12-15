module
public import Proofs.AbelianHeights.CoreArithmeticNs3132AbelianHeightsLe

@[expose] public section

namespace Arithmetic2.CompleteVarieties
open Arithmetic2.V.EffectiveForm

theorem abelian_heights_eq_lem_660 : CoreArithmeticNs3132 := by
  intro hPL h_step_hyp_40508 h_le_hyp_3118 hFE hCF G G' hL hS h_eq_hyp_2758 hBC h_mem_hyp_258 h_mem_hyp_3406 h_ne_zero_hyp_1504 h_le_hyp_3870
  exact ⟨fun h_mem_hyp_3848 => CoreArithmeticNs3132.abelian_heights_prop_lem_504 hPL h_step_hyp_40508 h_le_hyp_3118 hFE hCF hL.1 hS h_eq_hyp_2758 hBC h_mem_hyp_258 h_mem_hyp_3406 h_ne_zero_hyp_1504 h_le_hyp_3870 h_mem_hyp_3848
      (fun g d => (CoreArithmeticNs3132.log_le_lem_706 hL g d).1) (fun g d L h_le_hyp_4022 => (CoreArithmeticNs3132.log_le_lem_706 hL g d).2 L h_le_hyp_4022),
    fun h_mem_hyp_3848 => CoreArithmeticNs3132.abelian_heights_prop_lem_504 hPL h_step_hyp_40508 h_le_hyp_3118 hFE hCF hL.1 hS h_eq_hyp_2758 hBC h_mem_hyp_258 h_mem_hyp_3406 h_ne_zero_hyp_1504 h_le_hyp_3870 h_mem_hyp_3848
      (fun g d => (CoreArithmeticNs3132.log_le_lem_196 hL g d).1) (fun g d L h_le_hyp_4022 => (CoreArithmeticNs3132.log_le_lem_196 hL g d).2 L h_le_hyp_4022)⟩

end Arithmetic2.CompleteVarieties
