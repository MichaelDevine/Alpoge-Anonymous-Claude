module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurableMeasureIntegral104

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasurableMeasureNs72
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

theorem of_nnreal_lem_480 {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : aux_sym_10207.AuxNs829.nnrealDef_51 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ aux_decl_165 p) (l : Fin (r + 1)) : aux_sym_9833.AuxNs5949 n (aux_sym_10207.AuxNs829.aux_sym_10075 c U l) := by
  have hg : ∀ μ, aux_sym_9676 U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold aux_sym_9676
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (aux_sym_9676 U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [aux_sym_10207.AuxNs829.aux_sym_10075, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [aux_sym_10207.AuxNs829.aux_sym_10075, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [aux_sym_10207.AuxNs829.aux_sym_10075, hc.2 l j hj]

theorem aux_lem_5270 (n : ℕ) : aux_sym_9833.Cone.aux_sym_127 p n (fun _ _ => 0) = 0 := by
  simp [aux_sym_9833.Cone.aux_sym_127, aux_sym_9833.aux_sym_23, integralPrimeNnrealDef_3]

end aux_sym_10207.AuxNs829.MeasurableMeasureNs72
