import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLog
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart2

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights E E.CoreArithmeticNs3364 E.CoreArithmeticNs3914

theorem core_arithmetic_eq_lem_4888 : IsCoreArithmeticEqPred1396 := by
  intro scale hL T polynomial_rings_prop_lem_952 s m J hyp hl matrix_eq_zero_lem_168
  obtain ⟨mvpolyPolyDef_182⟩ := G.core_arithmetic_eq_lem_4178
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨-, n0, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  have linear_recurrence_eq_lem_486 : coreArithmeticDef_50 T.n * 530 ≠ 0 := by unfold coreArithmeticDef_50; omega
  have convexMeasureDef_696 : 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_eq_hyp_8096
    have h₁ : coreArithmeticDef_1512 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold coreArithmeticDef_1512; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_hyp_45786, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [coreArithmeticDef_850, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) matrix_eq_zero_lem_168)
  have hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_hyp_45786
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 convexMeasureDef_696)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := core_arithmetic_prop_lem_2590.val_fld_1744 core_arithmetic_prop_lem_3032 T.n _ _ _ _ J t (core_arithmetic_prop_of_log_lem_16 hT hK (log_le_lem_1422 n0 hT hK depth)) hQ h_eq_hyp_8096 h_step_hyp_45786
  obtain ⟨S, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes⟩ := hL d (ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact core_arithmetic_prop_lem_348 ⟨num, matrix_linear_mem_of_mvpoly_poly_lem_134, hQ, n0, h_eq_hyp_8096, h_step_hyp_45786, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans matrix_eq_zero_lem_168)
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow linear_recurrence_eq_lem_486 _))

end Arithmetic2.EffectiveAbcEngine
