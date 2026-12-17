module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureIntegrableZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

private theorem eq_of_nnreal_lem_107 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n (c • a) b = c * integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem eq_of_nnreal_lem_511 (n : ℕ) (c : ℝ≥0) (a b : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef n a (c • b) = c * integralNnrealFinsetDef n a b := by
  unfold integralNnrealFinsetDef
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem of_log_nnreal_lem_8 (c : ℝ≥0) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : auxDef_12108 sc)
    (h_step_463 : w.AuxNs3805 sc Q a) (h_step_25566 : w.AuxNs3805 sc Q (c • a))
    (h_step_1093 : w.AuxNs3805 sc Q ((1 / 2 : ℝ≥0) • (a + c • a))) {h_step_49150 : ZmodDistLogStruct2 w sc q ((1 / 2 : ℝ≥0) • (a + c • a))}
    (h_step_6966 : ZmodNnrealStruct h_step_49150) {h_step_46274 : ZmodDistLogStruct2 w sc q a} {h_step_25151 : ZmodDistLogStruct2 w sc q (c • a)}
    (ha : ZmodNnrealStruct h_step_46274) (hca : ZmodNnrealStruct h_step_25151) : aux_sym_7087 (AuxStruct302.smul c h_step_46274.toAuxStruct302) h_step_25151.toAuxStruct302 ((1 + c) * aux_decl_302 sc 2) := by
  intro X hX
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hc : (0 : ℝ) ≤ c := c.2
  obtain ⟨u, h_step_24134⟩ : ∃ u : ℝ, u = sc.T ^ (-(1 / 9 : ℝ)) := ⟨_, rfl⟩
  have hu0 : 0 < u := h_step_24134 ▸ Real.rpow_pos_of_pos aux_sym_4786 _
  have hu1 : u ≤ 1 := h_step_24134 ▸ Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have aux_sym_5406 : ∀ k : ℕ, u ^ k = sc.T ^ (-(1 / 9 : ℝ) * k) := fun k => by
    rw [h_step_24134, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
  have h_step_42112 : 1 / sc.T = u ^ 9 := by
    rw [aux_sym_5406]
    norm_num [Real.rpow_neg_one]
  have he1 : aux_decl_302 sc 1 = u ^ 3 := by
    rw [aux_sym_5406, aux_decl_302]
    norm_num
  have aux_sym_5187 : aux_decl_302 sc 2 = u := by
    rw [h_step_24134, aux_decl_302]
    norm_num
  have h_step_19619 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_step_14222 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have hna := abs_le.mp (ha.aux_sym_9005 X hX)
  have hnca := abs_le.mp (hca.aux_sym_9005 X hX)
  have hip := abs_le.mp (le_of_zmod_log_lem_10 hQ h_step_49029 hT h_step_463 h_step_25566 h_step_1093 h_step_6966 ha hca hX)
  rw [eq_of_nnreal_lem_107, eq_of_nnreal_lem_511] at hnca
  rw [eq_of_nnreal_lem_511] at hip
  rw [h_step_42112] at hna hnca
  rw [aux_sym_5187] at hip
  set g := integralNnrealFinsetDef sc.n a a
  set A := aux_sym_2804 (h_step_46274.Y X)
  set B := aux_sym_2804 (h_step_25151.Y X)
  set P := aux_sym_6129 (h_step_46274.Y X) (h_step_25151.Y X)
  have hd : dist ((AuxStruct302.smul c h_step_46274.toAuxStruct302).Y X) (h_step_25151.toAuxStruct302.Y X) ^ 2 = (c : ℝ) ^ 2 * A ^ 2 + B ^ 2 - 2 * c * P := by
    show dist (c • h_step_46274.Y X) (h_step_25151.Y X) ^ 2 = _
    rw [dist_lem, aux_eq_lem_14871, aux_sym_1725]
    ring
  have h1 : (c : ℝ) ^ 2 * A ^ 2 ≤ (c : ℝ) ^ 2 * (g + u ^ 9) :=
    mul_le_mul_of_nonneg_left (by linarith [hna.2]) (sq_nonneg _)
  have h3 : 2 * c * ((c : ℝ) * g - u ^ 2 / 100) ≤ 2 * c * P :=
    mul_le_mul_of_nonneg_left (by linarith [hip.1]) (by positivity)
  have hsq : dist ((AuxStruct302.smul c h_step_46274.toAuxStruct302).Y X) (h_step_25151.toAuxStruct302.Y X) ^ 2 ≤ ((1 + c) * aux_decl_302 sc 2) ^ 2 := by
    rw [hd, aux_sym_5187]
    have aux_sym_5336 : ((c : ℝ) ^ 2 + 1) * u ^ 9 ≤ ((c : ℝ) ^ 2 + 1) * u ^ 2 :=
      mul_le_mul_of_nonneg_left h_step_19619 (by positivity)
    have aux_sym_5555 : (c : ℝ) * (u ^ 2 / 100) ≤ (c : ℝ) * u ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg u]) hc
    nlinarith [hnca.2]
  have hK : 0 ≤ (1 + (c : ℝ)) * aux_decl_302 sc 2 := by rw [aux_sym_5187]; positivity
  exact (pow_le_pow_iff_left₀ dist_nonneg hK two_ne_zero).mp hsq

end aux_sym_10207.aux_sym_7357
