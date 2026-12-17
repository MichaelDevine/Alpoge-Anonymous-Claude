import Proofs.Measure.MeasureMatrixComplex15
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
open MeasureTheory Metric
theorem aux_lem_7069 : auxDef_2316 := by
  intro h_step_11496 aux_sym_4231 h_step_39488 n
  obtain ⟨c₀, hc₀, hN⟩ := aux_sym_4231 n
  set aux_sym_2554 : ℝ := 2 * (2 ^ ((c₀ + 1) * n + 2 + 1) * (8 * (c₀ : ℝ)) ^ ((c₀ + 1) * n + 2) *
      ((((c₀ + 1) * n + 2).factorial : ℕ) : ℝ)) * ((3 : ℝ) * 3 ^ c₀) ^ n with hCf
  refine ⟨c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈aux_sym_2554⌉₊, by omega, ?_⟩
  apply finset_sum_le_lem_120 h_step_11496 h_step_39488 n c₀ _ hc₀
    (fun D hD x hx y hy => ⟨(hN D hD x hx y hy).1, (hN D hD x hx y hy).2.1, (hN D hD x hx y hy).2.2.2.1⟩)
    (by omega) (by omega) (by omega) (by omega)
  have h1 := Nat.le_ceil aux_sym_2554
  have h2 : ((⌈aux_sym_2554⌉₊ : ℕ) : ℝ) ≤ ((c₀ + 8 * ((c₀ + 1) * n + 2) + n + 8 + ⌈aux_sym_2554⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast (by omega)
  linarith
end aux_sym_6671.aux_sym_10278
