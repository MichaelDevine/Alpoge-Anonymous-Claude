module
public import Proofs.Measure.MeasureZmodDistDefs4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.AuxNs1140
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem log_le_lem_477 {T k q : ℝ} (hT : 100 ≤ T) (aux_sym_6142 : 0 ≤ k) (hk : k ≤ T ^ 61) (aux_sym_2439 : 0 ≤ q) (hq : q ≤ T) :
    Real.log (1 + (k + 2 + q)) ≤ T ^ 2 := by
  have aux_sym_9572 : 1 ≤ T := by linarith
  have h_step_5093 : T ≤ T ^ 61 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h1 : 1 + (k + 2 + q) ≤ T ^ 62 := by
    have he : T ^ 62 = T * T ^ 61 := by ring
    rw [he]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ T - 1 by linarith) (show (0 : ℝ) ≤ T ^ 61 - T by linarith)]
  have hpos : 0 < 1 + (k + 2 + q) := by linarith
  have h_step_8625 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc Real.log (1 + (k + 2 + q)) ≤ Real.log (T ^ 62) := Real.log_le_log hpos h1
    _ = 62 * Real.log T := by rw [Real.log_pow]; norm_num
    _ ≤ 62 * T := by linarith
    _ ≤ T ^ 2 := by nlinarith

end aux_sym_9833.AuxNs1140
