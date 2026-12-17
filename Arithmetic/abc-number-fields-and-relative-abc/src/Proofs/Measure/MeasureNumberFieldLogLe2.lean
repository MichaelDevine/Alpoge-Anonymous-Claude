import Proofs.NumberField.NumberFieldLogEnnreal8
import Proofs.Measure.MeasureIntegralNumberFieldEqZero2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs2078

theorem log_le_lem_659 (ℓ aux_sym_3989 : Nat.Primes) :
    |(if aux_sym_3989 = ℓ then (-1 : ℝ) else 0)| ≤ (Real.log ℓ)⁻¹ * Real.log aux_sym_3989 := by
  have log : 0 < Real.log ℓ := Real.log_pos (by exact_mod_cast ℓ.2.one_lt)
  split_ifs with e
  · rw [e, inv_mul_cancel₀ log.ne', abs_neg, abs_one]
  · exact abs_zero.trans_le (mul_nonneg (inv_pos.2 log).le (Real.log_natCast_nonneg _))

end AuxNs2078

theorem aux_lem_30545 (merge : AuxNs4771) (sup : AuxNs3510.auxDef_10929) : AuxNs2078 := by
  classical
  intro A y z δ R hδ aux_sym_10730 aux_sym_403 hy hz ℓ n hn
  have hy' := (hy.aux_lem_11740 (le_max_left R δ)).aux_lem_26789 hδ
  have hz' := (hz.aux_lem_11740 (le_max_left R δ)).aux_lem_26789 hδ
  have h := merge A hδ (le_max_right R δ) aux_sym_10730 aux_sym_403 (hy.aux_lem_11740 (le_max_left R δ))
    (hz.aux_lem_11740 (le_max_left R δ)) (fun S => A.B.aux_sym_7820 ℓ S n) (AuxNs6059.aux_eq_zero_lem_1641 A ℓ n)
    (fun aux_sym_3989 => if aux_sym_3989 = ℓ then -1 else 0) (Real.log ℓ)⁻¹ (AuxNs2078.log_le_lem_659 ℓ) 0 le_rfl
    fun S S' hS hS' => by
      simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq]
      linarith [sup A ℓ S S' n hS hS']
  simp only [ite_mul, neg_one_mul, zero_mul, tsum_ite_eq, mul_zero, sub_zero] at h
  have top := AuxNs6059.aux_eq_zero_lem_800 A ℓ hn
  rw [AuxNs6059.integral_eq_lem_46 A ℓ aux_sym_10730.1 hn, AuxNs6059.integral_eq_lem_46 A ℓ aux_sym_403.1 hn,
    AuxNs6059.integral_eq_lem_46 A ℓ (aux_sym_10730.box aux_sym_403).1 hn,
    hy'.integral_lem_8 hδ (fun S => A.B.aux_sym_7820 ℓ S n) (AuxNs6059.aux_eq_zero_lem_1641 A ℓ n) top le_rfl,
    hz'.integral_lem_8 hδ (fun S => A.B.aux_sym_7820 ℓ S n) (AuxNs6059.aux_eq_zero_lem_1641 A ℓ n) top le_rfl,
    (hy'.box hδ hz').integral_lem_8 hδ (fun S => A.B.aux_sym_7820 ℓ S n) (AuxNs6059.aux_eq_zero_lem_1641 A ℓ n) top
      (r := 2 * ⌊max R δ / δ⌋₊) (by push_cast; linarith)]
  rw [Finset.sum_add_distrib, mul_add] at h
  push_cast
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2030
