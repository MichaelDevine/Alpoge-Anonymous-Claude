module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs618MatrixLinearExists
public import Proofs.MatrixLinear.AnalyticZeroFreeMatrixLinearLePart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem core_arithmetic_prop_of_zmod_lem_64 {k : ℕ} (hk : 1 ≤ k) (D : ConvexMeasureNs2026.Data2 A.M k) (h_step_hyp_7600 : ConvexMeasureNs2026.Data2 A.M (k + 1)) (CoreArithmeticNs1746 : ZMod P → ConvexMeasureNs2026.Data2 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_hyp_7600.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_hyp_7600.z w.castSucc = D.z w)
    (h_integrable_hyp_56 : ∀ w : Fin k, h_step_hyp_7600.R w.castSucc = D.R w)
    (h_step_hyp_15664 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).g w.castSucc = D.g w) (witt_subspace_prop_lem_538 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).z w.castSucc = D.z w)
    (h_supp_mem_hyp_58 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) {θ : ℝ} (hθ : 0 < θ) (h_le_hyp_10488 : θ ≤ 1)
    (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ ((P : ℕ) : ℝ) * (1 - θ)) {T₀ h_step_hyp_18052 F₁ : A.M.F} (F₂ : ZMod P → A.M.F)
    (u : ZMod P → ℤ) (hu : ∀ v, ((u v : ℤ) : ZMod P) = v) (hT : A.primeDef_126 P T₀ ⊞₂ A.primeDef_126 P h_step_hyp_18052 = 0)
    (hF : ∀ v, A.primeDef_126 P F₁ ⊞₂ A.primeDef_126 P (F₂ v) = A.primeDef_126 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : ZMod P → A.M.F) (hy : ConvexMeasureNs836 y R) (hx : ∀ v, ConvexMeasureNs836 (x v) R)
    (h_step_hyp_22532 : h_step_hyp_7600.g (Fin.last k) = matrixDef_26 OnePoint.infty) (h_step_hyp_7002 : h_step_hyp_7600.z (Fin.last k) = y)
    (h_mem_hyp_2112 : h_step_hyp_7600.R (Fin.last k) = R)
    (hgl : ∀ v, (CoreArithmeticNs1746 v).g (Fin.last k) = convexMeasureDef_306 (u v)) (h_log_height_finrank_le_hyp : ∀ v, (CoreArithmeticNs1746 v).z (Fin.last k) = x v)
    (h_step_hyp_27298 : ∀ v, (CoreArithmeticNs1746 v).R (Fin.last k) = R)
    {δ : ℝ} (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {MatrixLinearNs814 D₁ m₁ m₂ err : ℝ} (h_sum_hyp_8 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs814 + err)
    (hh : (k : ℝ) ^ 2 * MatrixLinearNs814 - 2 * k * D₁ - err ≤ norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2)
    (hinf : 2 * k * (hi * m₁ + D₁) - err ≤ norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2)
    (core_arithmetic_eq_lem_15176 : ∀ v, 2 * k * lo * m₂ - err ≤ norm_integral_eq_of_measurable_lem ((CoreArithmeticNs1746 v).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 - norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (h_step_hyp_18182 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ err) (hxn : ∀ v, norm_integral_eq_of_measurable_lem (x v) ^ 2 ≤ err) (hδ : δ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ err)
    (v : ZMod P) :
    CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
  have hp : ((0 : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have h_step_hyp_56588 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_eq_hyp_1618 : (0 : ℝ) < hi := lt_of_lt_of_le h_step_hyp_56588 (by exact_mod_cast hlh)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_lem_1694 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  set r := norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) with h_step_hyp_7974
  have h_abs_le_hyp_118 : 0 ≤ MatrixLinearNs814 + err / (k : ℝ) ^ 2 := by
    have h0 := hz ⟨0, hk⟩
    have : 0 ≤ (k : ℝ) ^ 2 * MatrixLinearNs814 + err := le_trans (by positivity) h0
    have : 0 ≤ ((k : ℝ) ^ 2 * MatrixLinearNs814 + err) / (k : ℝ) ^ 2 := div_nonneg this core_arithmetic_eq_lem_1694.le
    calc (0 : ℝ) ≤ ((k : ℝ) ^ 2 * MatrixLinearNs814 + err) / (k : ℝ) ^ 2 := this
      _ = MatrixLinearNs814 + err / (k : ℝ) ^ 2 := by field_simp
  have hζ : ∀ w, norm_integral_eq_of_measurable_lem (D.z w) ≤ Real.sqrt (MatrixLinearNs814 + err / (k : ℝ) ^ 2) := by
    intro w
    have h1 : norm_integral_eq_of_measurable_lem (D.z w) ^ 2 ≤ MatrixLinearNs814 + err / (k : ℝ) ^ 2 := by
      have h2 := hz w
      calc norm_integral_eq_of_measurable_lem (D.z w) ^ 2 = ((k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z w) ^ 2) / (k : ℝ) ^ 2 := by field_simp
        _ ≤ ((k : ℝ) ^ 2 * MatrixLinearNs814 + err) / (k : ℝ) ^ 2 := by gcongr
        _ = MatrixLinearNs814 + err / (k : ℝ) ^ 2 := by field_simp
    have h3 := Real.abs_le_sqrt h1
    rwa [abs_of_nonneg (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)] at h3
  have matrix_linear_eq_lem_5466 := matrix_linear_ne_zero_lem_48 D hζ hp
  rw [Real.sq_sqrt h_abs_le_hyp_118] at matrix_linear_eq_lem_5466
  have h_le_hyp_3794 : D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ k * D₁ + err := by
    have : (k : ℝ) ^ 2 * (MatrixLinearNs814 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * MatrixLinearNs814 + err := by field_simp
    rw [this] at matrix_linear_eq_lem_5466
    nlinarith [hh]
  have hci := matrix_linear_le_lem_2238 D h_step_hyp_7600 hgi hzi h_integrable_hyp_56 hp
  rw [h_step_hyp_22532, h_step_hyp_7002, h_mem_hyp_2112] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 5 * err / 2 ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - D.matrixLinearDef_38.matrix_linear_le_lem_12 := by
    nlinarith [hci, hinf, h_step_hyp_18182, h_le_hyp_3794]
  have h₂ : ∀ w, (k : ℝ) * lo * m₂ - 3 * err / 2 ≤ D.matrixLinearDef_38.matrixDef_630 (convexMeasureDef_306 (u w)) (x w) R := by
    intro w
    have h_exp_le_hyp_16 := matrix_linear_le_lem_2238 D (CoreArithmeticNs1746 w) (h_step_hyp_15664 w) (witt_subspace_prop_lem_538 w) (h_supp_mem_hyp_58 w) hp
    rw [hgl w, h_log_height_finrank_le_hyp w, h_step_hyp_27298 w] at h_exp_le_hyp_16
    nlinarith [h_exp_le_hyp_16, core_arithmetic_eq_lem_15176 w, hxn w]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_eq_hyp_1618]
    linarith [hb]
  have key := matrix_linear_exists_lem_456 P D hlo hlh hθ h_le_hyp_10488 h_eq_hyp_4880 F₂ u hu hT hF hq x hy hx h_step_hyp_37684 hxd h₁ h₂ hb' le_rfl v
  have h_step_hyp_27092 : 0 ≤ 1 + 1 / θ := by positivity
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 5 * err / 2) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) + (1 + (hi / lo : ℝ)) * δ * r ≤
      5 * (1 + (hi / lo : ℝ)) * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 3 * err / 2) = k * hi * m₂ - (hi / lo : ℝ) * (3 * err / 2) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_sum_hyp_8]
  calc CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ (1 + 1 / θ) * max _ 0 := key
    _ ≤ (1 + 1 / θ) * (5 * (1 + (hi / lo : ℝ)) * err) := by
      apply mul_le_mul_of_nonneg_left _ h_step_hyp_27092
      exact max_le ho (by positivity)

end AnalyticZeroFree
