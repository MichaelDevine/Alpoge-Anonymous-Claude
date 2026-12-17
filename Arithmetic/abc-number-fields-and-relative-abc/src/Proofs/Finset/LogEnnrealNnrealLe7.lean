import Proofs.Metric.CoprimeDistLog3
import Proofs.Measure.MeasureMatrixDetLe2
import Proofs.Measure.MeasureIntegralMatrixEq4
import Proofs.General.LogEnnrealNnreal2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs124
open aux_sym_4249 aux_sym_4249.aux_sym_279 aux_sym_10020

theorem aux_le_lem_2155 {A : aux_sym_279} (d : AuxNs273 A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.AuxNs457 S)
    (hT : A.AuxNs457 T) : 0 ≤ logDef_89 A q S T := by
  have h : Real.log q * A.auxDef_9267 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.auxDef_9267 ℓ S T := by
    have h' := (AuxNs6456.log_lem_21 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold logDef_89 AuxNs1675.logSumDef_10
  linarith

theorem aux_lem_28317 : aux_sym_3388 := by
  intro A d q n S T hS hT
  refine ⟨aux_le_lem_2155 d q hS hT, ?_⟩
  have aux_sym_8921 := d.aux_lem_171 hS hT
  have hb := aux_sym_279.aux_le_lem_8079 q d hS hT n
  have aux_sym_5417 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb aux_sym_5417
  simp only [Fintype.card_unit, Nat.cast_one] at aux_sym_8921
  unfold AuxNs3026 logDef_89 AuxNs1675.logSumDef_10
  linarith [hb', aux_sym_8921]

end aux_sym_5167.E.AuxNs124
