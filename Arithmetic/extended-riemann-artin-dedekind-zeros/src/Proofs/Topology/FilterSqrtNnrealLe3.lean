module

public import Proofs.Topology.ZmodFilterLog6
public import Proofs.General.ExpLogNnreal3
public import Proofs.General.ExpLogSqrt5
public import Proofs.Metric.DistNnrealLe8
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodLog5
public import Proofs.Measure.MeasureZmodDist15
public import Proofs.Measure.MeasureZmodDistEq4


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.AuxNs206.FilterSqrtNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem aux_le_lem_8787 {sc : AuxStruct286} (hT : auxDef_12108 sc) {M Λ : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_24673 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    auxDef_10536 sc / 2 * Real.sqrt M + Λ * aux_sym_406 (M * (sc.T ^ 4)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) ≤ aux_decl_302 sc 9 := by
  obtain ⟨h_step_44532, -, -⟩ := hT
  generalize h_step_53689 : sc.T = T at hM hΛ h_step_44532 ⊢
  have h_step_17156 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_44532
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_step_17156
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_step_17156
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have hc : auxDef_10536 sc = T ^ (-(1 / 27 : ℝ)) := by
    rw [auxDef_10536, aux_decl_302, h_step_53689]; norm_num
  have h_step_38540 : aux_decl_302 sc 9 = (T ^ ((1 / 3 : ℝ) ^ 9))⁻¹ := by
    rw [aux_decl_302, h_step_53689, Real.rpow_neg aux_sym_4786.le]
  rw [h_step_38540]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = T ^ ((1 / 3 : ℝ) ^ 9) := ⟨_, rfl⟩
  rw [← hb]
  have aux_sym_989 : 0 < b := hb ▸ Real.rpow_pos_of_pos aux_sym_4786 _
  have aux_sym_799 : auxDef_10536 sc / 2 * Real.sqrt M ≤ b⁻¹ / 2 := by
    rw [hc]
    have aux_sym_4200 : T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ b⁻¹ := by
      rw [← Real.rpow_add aux_sym_4786, hb, ← Real.rpow_neg aux_sym_4786.le]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    calc T ^ (-(1 / 27 : ℝ)) / 2 * Real.sqrt M ≤ T ^ (-(1 / 27 : ℝ)) / 2 * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (T ^ (-(1 / 27 : ℝ)) * T ^ (1 / 2000 : ℝ)) / 2 := by ring
      _ ≤ b⁻¹ / 2 := by linarith
  have h_step_31128 : 0 ≤ M * (T ^ 4)⁻¹ := by positivity
  have h_step_51316 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have hτ : M * (T ^ 4)⁻¹ ≤ (T ^ 3)⁻¹ := by
    calc M * (T ^ 4)⁻¹ ≤ T * (T ^ 4)⁻¹ := mul_le_mul_of_nonneg_right (hM.trans h_step_51316) (by positivity)
      _ = (T ^ 3)⁻¹ := by
        rw [show T ^ 4 = T * T ^ 3 by ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ aux_sym_4786.ne', one_mul]
  have h_step_46343 : (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_mul aux_sym_4786.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le]; norm_cast
  have hκ : aux_sym_406 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have aux_sym_7472 : 3 * (M * (T ^ 4)⁻¹) ^ ((3 : ℝ) / 4) + M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : M * (T ^ 4)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_step_51316 (Real.rpow_nonneg aux_sym_4786.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
      have e2 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [e2]; linarith
    rw [aux_sym_9833.aux_sym_406, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt aux_sym_7472
  have h_step_20947 : Λ * aux_sym_406 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ b⁻¹ / 2 := by
    have hab : T ^ (1 / 100 : ℝ) * b ≤ T ^ (1 / 2 : ℝ) := by
      rw [hb, ← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hcc : T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) = T := by rw [← Real.rpow_add aux_sym_4786]; norm_num
    have h_step_40515 : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have aux_sym_755 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [aux_sym_755]; exact Real.rpow_le_rpow (by norm_num) h_step_17156 (by norm_num)
    have key : 4 * (T ^ (1 / 100 : ℝ) * b) ≤ T := by
      calc 4 * (T ^ (1 / 100 : ℝ) * b) ≤ 4 * T ^ (1 / 2 : ℝ) := by linarith
        _ ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h_step_40515 (Real.rpow_nonneg aux_sym_4786.le _)
        _ = T := hcc
    have h_step_18868 : 0 ≤ aux_sym_406 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) := by rw [aux_sym_9833.aux_sym_406]; exact Real.sqrt_nonneg _
    have hb' : b ≠ 0 := aux_sym_989.ne'
    have hT' : T ≠ 0 := aux_sym_4786.ne'
    calc Λ * aux_sym_406 (M * (T ^ 4)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_step_18868 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = (4 * (T ^ (1 / 100 : ℝ) * b) / T) * (b⁻¹ / 2) := by field_simp; ring
      _ ≤ 1 * (b⁻¹ / 2) := mul_le_mul_of_nonneg_right ((div_le_one aux_sym_4786).2 key) (by positivity)
      _ = b⁻¹ / 2 := one_mul _
  linarith

end aux_sym_10207.Base.AuxNs206.FilterSqrtNs4
