import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLogPart2
import Proofs.CoreArithmetic.EffectiveAbcEngineCoreArithmeticLePart7
import Proofs.CombinatoricsGraph.CoreArithmeticNs3364CombinatoricsGraphLePart5
import Proofs.CoreArithmetic.ConvexMeasureNs1404CoreArithmeticEq

noncomputable section
namespace Arithmetic2.EffectiveAbcEngine
open PlacedTensorLiouville PlacedTensorLiouville.Heights E E.CoreArithmeticNs3914

theorem core_arithmetic_prop_lem_1198 (scale : IsLogExistsPred44) (hL : IsLogCardExistsPred) {T : WittSubspaceNs848} {polynomial_rings_prop_lem_952 : T.V → ℝ}
    {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m Q₀ : ℕ} {J : ℝ} (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hl : ∀ r ∈ T.rules, 0 ≤ polynomial_rings_prop_lem_952 r.z ∧ polynomial_rings_prop_lem_952 r.z ≤ T.k)
    (matrix_eq_zero_lem_168 : coreArithmeticDef_850 T.n m ≤ J) (h_step_hyp_43780 : (100 * m ^ 3) ^ 12 ≤ Q₀) : IsPrimeZmodExistsPred8 T polynomial_rings_prop_lem_952 s m Q₀ J := by
  obtain ⟨mvpolyPolyDef_182⟩ := G.core_arithmetic_eq_lem_4178
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨-, n0, hQ, h_eq_hyp_8096⟩ := ExplicitBounds.CoreArithmeticNs3364.core_arithmetic_le_lem_5446 hyp
  have convexMeasureDef_696 : 10 ^ 6 * (ExplicitBounds.coreArithmeticDef_2508 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_eq_hyp_8096
    have h₁ : ExplicitBounds.coreArithmeticDef_2508 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold ExplicitBounds.coreArithmeticDef_2508; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (ExplicitBounds.coreArithmeticDef_2508 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_hyp_45786, hK, depth⟩ := scale T.n (((100 * m ^ 3 : ℕ) : ℝ) ^ 200) J n0
    (one_le_pow₀ (by exact_mod_cast le_trans (by norm_num) hQ)) (le_of_eq_of_le (by
      simp only [coreArithmeticDef_850, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]) matrix_eq_zero_lem_168)
  have hT : 10 ^ 6 * ((ExplicitBounds.coreArithmeticDef_2508 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_hyp_45786
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 convexMeasureDef_696)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := ExplicitBounds.CoreArithmeticNs3364.card_le_lem_740 (core_arithmetic_prop_of_log_lem_16 hT hK (log_le_lem_1422 n0 hT hK depth)) hQ h_eq_hyp_8096 h_step_hyp_45786
  obtain ⟨S, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes⟩ := hL d (ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.core_arithmetic_eq_lem_5412 d) T.n J t _ n0 hT hK depth s₁ s₂
  exact core_arithmetic_prop_lem_348 ⟨num, matrix_linear_mem_of_mvpoly_poly_lem_134, hQ, n0, h_eq_hyp_8096, h_step_hyp_45786, sizes⟩ hyp hl ((Nat.cast_nonneg _).trans matrix_eq_zero_lem_168) h_step_hyp_43780

theorem core_arithmetic_eq_lem_4888 : IsCoreArithmeticEqPred1396 := fun scale hL T _ _ m _ hyp hl matrix_eq_zero_lem_168 =>
  have hQ := (ExplicitBounds.CoreArithmeticNs3364.core_arithmetic_le_lem_5446 hyp).2.2.1
  core_arithmetic_prop_lem_1198 scale @hL hyp hl matrix_eq_zero_lem_168
    (((Nat.pow_le_pow_right (by omega) (by norm_num)).trans (Nat.le_mul_of_pos_right _ (by positivity))).trans
      (Nat.le_self_pow (by unfold coreArithmeticDef_50; omega) _))

end Arithmetic2.EffectiveAbcEngine
