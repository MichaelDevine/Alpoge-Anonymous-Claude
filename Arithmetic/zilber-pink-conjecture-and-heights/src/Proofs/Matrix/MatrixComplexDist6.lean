import Proofs.Matrix.MatrixDetTrace38
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Measure.MeasureMatrixSubmodule15
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278
open Matrix Complex
open W hiding AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open Metric
theorem aux_lem_27500 : AuxNs2779 := by
  unfold AuxNs2779 detDef_8
  intro N
  refine ⟨(N * N + N + 1) + (N * N + N + 8) + (10 + ((N * N + N + 1 + 2) * N + 3) * (2 * N)), ?_⟩
  intro D X hn hS hX M Z y hT
  have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_1054 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  have h1b : (1 : ℝ) ≤ X + Z + 2 := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨P, hP⟩ := le_of_det_lem_10 N D X hn hS hX Z y hT
    exact ⟨P, fun i => (hP i).trans (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))⟩
  · intro γ hγ aux_sym_8036 h3
    have aux_sym_6653 : 0 ≤ aux_decl_452 D y (aux_sym_47 γ y) := aux_le_lem_8689 D hT.1 _
    constructor
    · have h := le_of_det_lem_2 N D X hn hS hX M Z y hT γ hγ aux_sym_8036 h3
      exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1b (Nat.le_add_left _ _)) aux_sym_6653)
    · have h := le_of_det_lem_7 N D X hn hS hX M Z y hT γ hγ aux_sym_8036
      refine h.trans ?_
      have h_step_26893 : (1 : ℝ) ≤ 1 + aux_decl_452 D y (aux_sym_47 γ y) := by linarith
      exact mul_le_mul (pow_le_pow_right₀ h1b (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)))
        (pow_le_pow_right₀ h_step_26893 (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))) (by positivity) (by positivity)
end aux_sym_6671.aux_sym_10278
