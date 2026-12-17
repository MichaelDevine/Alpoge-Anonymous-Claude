import Proofs.Measure.MeasureIntegralNumberField

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs4296

theorem aux_le_lem_2155 (A : AuxStruct6) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.auxDef_9267 ℓ S T) : 0 ≤ A.B.logDef_89 q S T := by
  have h' : Real.log q * A.B.auxDef_9267 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.auxDef_9267 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold AuxNs4244.logDef_89 AuxNs4244.aux_decl_345
  linarith

end AuxNs4296

theorem aux_lem_32120 (deg : AuxNs3510.auxDef_3589) (summable : AuxNs3510.AuxNs3717)
    (h_step_48624 : AuxNs3510.auxDef_10929) : auxDef_13165 := by
  intro A q n S T hS hT
  refine ⟨AuxNs4296.aux_le_lem_2155 A q (summable A S T hS hT), ?_⟩
  have aux_sym_8921 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (h_step_48624 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold AuxStruct6.AuxNs3026 AuxNs4244.logDef_89
  linarith [hb, aux_sym_8921]

end aux_sym_5167.aux_sym_10058.AuxNs263
