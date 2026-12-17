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

namespace aux_sym_10207.Base.AuxNs206.FilterSqrtNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357 aux_sym_10207.AuxNs259 aux_sym_10207.Filter

theorem sqrt_le_lem_18 {sc : AuxStruct286} (hT : auxDef_12108 sc) {M Λ : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_24673 : 0 ≤ Λ) (hΛ : Λ ≤ sc.T ^ (1 / 100 : ℝ)) :
    Λ * aux_sym_406 ((sc.T ^ 9)⁻¹) (sc.T ^ (1 / 1000 : ℝ)) + aux_decl_302 sc 3 + 2 * (aux_decl_302 sc 2 * Real.sqrt M) ≤ aux_decl_302 sc 9 := by
  obtain ⟨h_step_44532, -, -⟩ := hT
  have e2 : aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by rw [aux_sym_10207.aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_7858 : aux_decl_302 sc 3 = sc.T ^ (-(1 / 27 : ℝ)) := by rw [aux_sym_10207.aux_sym_7357.aux_decl_302]; norm_num
  have aux_sym_1340 : aux_decl_302 sc 9 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) := rfl
  rw [e2, aux_sym_7858, aux_sym_1340]
  generalize h_step_53689 : sc.T = T at hM hΛ h_step_44532 ⊢
  have h_step_17156 : (16 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h_step_44532
  have aux_sym_9572 : (1 : ℝ) ≤ T := le_trans (by norm_num) h_step_17156
  have aux_sym_4786 : (0 : ℝ) < T := lt_of_lt_of_le (by norm_num) h_step_17156
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ (-(1 / 27 : ℝ)) := ⟨_, rfl⟩
  rw [← hu]
  have h5 : (5 : ℝ) ≤ T ^ (1 / 54 : ℝ) := by
    have hp : (5 : ℝ) ^ 54 ≤ T :=
      calc (5 : ℝ) ^ 54 ≤ 10 ^ 54 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ T := h_step_44532
    have aux_sym_6595 : (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (5 : ℝ) = ((5 : ℝ) ^ 54) ^ (1 / 54 : ℝ) := aux_sym_6595
      _ ≤ T ^ (1 / 54 : ℝ) := Real.rpow_le_rpow (by positivity) hp (by norm_num)
  have h4 : 5 * u ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by
    have hs : u = T ^ (-(1 / 54 : ℝ)) * T ^ (-(1 / 54 : ℝ)) := by
      rw [hu, ← Real.rpow_add aux_sym_4786]; norm_num
    have hpos : 0 < T ^ (1 / 54 : ℝ) := Real.rpow_pos_of_pos aux_sym_4786 _
    have hs1 : 5 * T ^ (-(1 / 54 : ℝ)) ≤ 1 := by
      rw [Real.rpow_neg aux_sym_4786.le, ← div_eq_mul_inv, div_le_one hpos]; exact h5
    have aux_sym_4074 : T ^ (-(1 / 54 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have hnn : 0 ≤ T ^ (-(1 / 54 : ℝ)) := Real.rpow_nonneg aux_sym_4786.le _
    calc 5 * u = (5 * T ^ (-(1 / 54 : ℝ))) * T ^ (-(1 / 54 : ℝ)) := by rw [hs]; ring
      _ ≤ 1 * T ^ (-(1 / 54 : ℝ)) := mul_le_mul_of_nonneg_right hs1 hnn
      _ ≤ T ^ (-((1 / 3 : ℝ) ^ 9)) := by rw [one_mul]; exact aux_sym_4074
  have hsq : Real.sqrt M ≤ T ^ (1 / 2000 : ℝ) := by
    calc Real.sqrt M ≤ Real.sqrt (T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hM
      _ = T ^ (1 / 2000 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul aux_sym_4786.le]; norm_num
  have aux_sym_2947 : 2 * (T ^ (-(1 / 9 : ℝ)) * Real.sqrt M) ≤ 2 * u := by
    have aux_sym_4200 : T ^ (-(1 / 9 : ℝ)) * T ^ (1 / 2000 : ℝ) ≤ u := by
      rw [hu, ← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    have := mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg aux_sym_4786.le (-(1 / 9 : ℝ)))
    linarith
  have h_step_51316 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one T
  have h_step_31128 : 0 ≤ (T ^ 9)⁻¹ := by positivity
  have hτ : (T ^ 9)⁻¹ ≤ (T ^ 3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have h_step_46343 : ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ (T ^ 2)⁻¹ := by
    calc ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) ≤ ((T ^ 3)⁻¹) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_step_31128 hτ (by norm_num)
      _ = T ^ ((-3 : ℝ) * (3 / 4)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_neg aux_sym_4786.le, ← Real.rpow_mul aux_sym_4786.le]; norm_num
      _ ≤ T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = (T ^ 2)⁻¹ := by rw [Real.rpow_neg aux_sym_4786.le]; norm_cast
  have hκ : aux_sym_406 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 / T := by
    have aux_sym_7472 : 3 * ((T ^ 9)⁻¹) ^ ((3 : ℝ) / 4) + (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (2 / T) ^ 2 := by
      have h2 : (T ^ 9)⁻¹ * T ^ (1 / 1000 : ℝ) ≤ (T ^ 3)⁻¹ * T :=
        mul_le_mul hτ h_step_51316 (Real.rpow_nonneg aux_sym_4786.le _) (by positivity)
      have e1 : (T ^ 3)⁻¹ * T = (T ^ 2)⁻¹ := by
        rw [show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
      have h_step_21217 : (2 / T) ^ 2 = 4 * (T ^ 2)⁻¹ := by rw [div_pow, div_eq_mul_inv]; norm_num
      rw [h_step_21217]; linarith
    rw [aux_sym_9833.aux_sym_406, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 / T)]
    exact Real.sqrt_le_sqrt aux_sym_7472
  have h_step_20947 : Λ * aux_sym_406 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ 2 * u := by
    have h_step_18868 : 0 ≤ aux_sym_406 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) := by
      rw [aux_sym_9833.aux_sym_406]; exact Real.sqrt_nonneg _
    have aux_sym_4200 : T ^ (1 / 100 : ℝ) * T⁻¹ ≤ u := by
      rw [hu, ← Real.rpow_neg_one, ← Real.rpow_add aux_sym_4786]
      exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    calc Λ * aux_sym_406 ((T ^ 9)⁻¹) (T ^ (1 / 1000 : ℝ)) ≤ T ^ (1 / 100 : ℝ) * (2 / T) :=
          mul_le_mul hΛ hκ h_step_18868 (Real.rpow_nonneg aux_sym_4786.le _)
      _ = 2 * (T ^ (1 / 100 : ℝ) * T⁻¹) := by ring
      _ ≤ 2 * u := by linarith
  linarith

end aux_sym_10207.Base.AuxNs206.FilterSqrtNs2
