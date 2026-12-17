module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodDist35

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_86.SqrtNnrealNs

open aux_sym_9833

theorem aux_le_lem_2080 {T : ℝ} (hT : 1 ≤ T) :
    aux_sym_406 (T ^ (-3 : ℝ)) (T ^ (1 / 2 : ℝ)) ≤ 2 * T ^ (-(9 / 8) : ℝ) := by
  have aux_sym_4786 : 0 < T := lt_of_lt_of_le one_pos hT
  have h1 : (T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) = T ^ (-(9 / 4) : ℝ) := by
    rw [← Real.rpow_mul aux_sym_4786.le]; norm_num
  have h2 : T ^ (-3 : ℝ) * T ^ (1 / 2 : ℝ) = T ^ (-(5 / 2) : ℝ) := by
    rw [← Real.rpow_add aux_sym_4786]; norm_num
  have h3 : T ^ (-(5 / 2) : ℝ) ≤ T ^ (-(9 / 4) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h4 : (2 * T ^ (-(9 / 8) : ℝ)) ^ 2 = 4 * T ^ (-(9 / 4) : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul aux_sym_4786.le]; norm_num
  unfold aux_sym_406
  rw [h1, h2]
  calc Real.sqrt (3 * T ^ (-(9 / 4) : ℝ) + T ^ (-(5 / 2) : ℝ))
      ≤ Real.sqrt ((2 * T ^ (-(9 / 8) : ℝ)) ^ 2) := by
        apply Real.sqrt_le_sqrt; rw [h4]; linarith
    _ = 2 * T ^ (-(9 / 8) : ℝ) := Real.sqrt_sq (by positivity)

theorem le_of_nnreal_lem_121 {sc : AuxStruct286} (aux_sym_9897 : aux_sym_7357.auxDef_12108 sc) {r : ℕ} {ρ₀ : ℝ≥0} (hρ : (r : ℝ) + ρ₀ ≤ sc.T) :
    ((r : ℝ) + ρ₀) * (2 * aux_sym_406 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ))) ≤ aux_sym_7357.aux_decl_302 sc 5 := by
  have h_step_34892 : (10 : ℝ) ^ 5000 ≤ sc.T := aux_sym_9897.1
  have h_step_16492 : (4 : ℝ) ^ 9 ≤ sc.T := by
    have a : (4 : ℝ) ^ 9 ≤ 10 ^ 6 := by norm_num
    have b : (10 : ℝ) ^ 6 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact a.trans (b.trans h_step_34892)
  have hT : 1 ≤ sc.T := le_trans (by norm_num) h_step_16492
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le one_pos hT
  have hw : 0 ≤ (r : ℝ) + ρ₀ := by positivity
  have hk := aux_le_lem_2080 hT
  have h4 : (4 : ℝ) ≤ sc.T ^ (1 / 9 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) h_step_16492 (by norm_num : (0 : ℝ) ≤ 1 / 9)
    have e : ((4 : ℝ) ^ 9) ^ (1 / 9 : ℝ) = 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [e] at h
  have h5 : sc.T ^ (1 / 9 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hsplit : aux_sym_7357.aux_decl_302 sc 5 = sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
    unfold aux_sym_7357.aux_decl_302; rw [← Real.rpow_add aux_sym_4786]; norm_num
  have aux_sym_8200 : sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (-(1 / 8) : ℝ) := by
    rw [show sc.T * sc.T ^ (-(9 / 8) : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-(9 / 8) : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add aux_sym_4786]; norm_num
  calc ((r : ℝ) + ρ₀) * (2 * aux_sym_406 (sc.T ^ (-3 : ℝ)) (sc.T ^ (1 / 2 : ℝ)))
      ≤ sc.T * (2 * (2 * sc.T ^ (-(9 / 8) : ℝ))) := by
        apply mul_le_mul hρ (by linarith) (by
          have := Real.sqrt_nonneg (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * sc.T ^ (1 / 2 : ℝ))
          unfold aux_sym_406; positivity) aux_sym_4786.le
    _ = 4 * sc.T ^ (-(1 / 8) : ℝ) := by rw [← aux_sym_8200]; ring
    _ ≤ sc.T ^ ((1 : ℝ) / 8 - (1 / 3) ^ 5) * sc.T ^ (-(1 / 8) : ℝ) := by
        apply mul_le_mul_of_nonneg_right (h4.trans h5) (by positivity)
    _ = aux_sym_7357.aux_decl_302 sc 5 := hsplit.symm

end aux_sym_10207.aux_sym_86.SqrtNnrealNs
