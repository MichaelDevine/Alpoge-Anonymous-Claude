module
public import Proofs.ConvexMeasure.WittSubspaceNs8CardLtPred16
public import Proofs.ConvexMeasure.WittSubspaceNs8ExpLe108
public import Proofs.CoreArithmetic.WittSubspaceNs8AbsLe2266
public import Proofs.ConvexMeasure.ConvexMeasureNs852ConvexMeasureLe

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.WittSubspaceNs8

open AnalyticZeroFree.CoreArithmeticNs3406 MeasureTheory Set AnalyticZeroFree.ConvexMeasureNs852
open scoped ENNReal

def IsAbsSumLePred4 (B₁ A a : ℕ) : ℝ := a * logDef_4 B₁ / A

theorem abs_sum_le_lem_52 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : 0 < A) {μ : ℝ} (hμ : 0 < μ) :
    |logDef_4 B₁ / A * ∑ a ∈ Finset.Icc 1 A, depth (convexMeasureDef_900 B₁) (IsAbsSumLePred4 B₁ A a) μ / μ -
        convexMeasureDef_900 B₁ / 96 * convexMeasureDef_168 μ| ≤
      (1 + convexMeasureDef_900 B₁ * logDef_4 B₁ / A) * min 1 (1 / μ) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have h_le_hyp_7274 : (12 : ℝ) ≤ (convexMeasureDef_900 B₁ : ℝ) := by
    have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
    simp only [convexMeasureDef_900]; push_cast; linarith
  have hm : (0 : ℝ) < convexMeasureDef_900 B₁ := by linarith
  have diff_on_diff_exists_lem_8 : 0 < Real.log (convexMeasureDef_900 B₁ : ℝ) := Real.log_pos (by linarith)
  have h_step_hyp_61992 : 0 < logDef_4 B₁ := by unfold logDef_4; positivity
  have h_log_hyp_380 : Real.log (convexMeasureDef_900 B₁ : ℝ) ≤ logDef_4 B₁ := by unfold logDef_4; linarith
  have hf : Antitone fun c => depth (convexMeasureDef_900 B₁) c μ := convex_measure_le_lem_3638 hm μ
  have core_arithmetic_eq_zero_lem_46 : ∀ c, 0 ≤ depth (convexMeasureDef_900 B₁) c μ := fun c => ENNReal.toReal_nonneg
  set h := logDef_4 B₁ / A with h_step_hyp_23056
  have hh : 0 ≤ h := by positivity
  have h_step_hyp_20170 : (A : ℝ) * h = logDef_4 B₁ := by rw [h_step_hyp_23056]; field_simp
  obtain ⟨hR1, h_le_hyp_668⟩ := sum_integral_le_lem_10 hf hh A
  rw [h_step_hyp_20170] at hR1 h_le_hyp_668
  set F : ℕ → ℝ := fun k => depth (convexMeasureDef_900 B₁) ((k : ℝ) * h) μ with hF
  set T := ∑ k ∈ Finset.range A, F (k + 1) with hT
  have h_le_hyp_12870 : h * T ≤ ∫ c in (0 : ℝ)..logDef_4 B₁, depth (convexMeasureDef_900 B₁) c μ := hR1
  have h_finrank_sum_mem_hyp : ∑ k ∈ Finset.range A, F k = T + F 0 - F A := by
    have := Finset.sum_range_sub' F A
    rw [Finset.sum_sub_distrib] at this
    linarith
  have h_step_hyp_42246 : ∫ c in (0 : ℝ)..logDef_4 B₁, depth (convexMeasureDef_900 B₁) c μ ≤ h * (T + F 0 - F A) := by
    rw [← h_finrank_sum_mem_hyp]; exact h_le_hyp_668
  have hF0 : F 0 ≤ (convexMeasureDef_900 B₁ : ℝ) * min μ 1 / 8 := by
    simp only [hF]; exact log_le_lem_12 hm hμ
  have h_mem_hyp_3406 : 0 ≤ F A := core_arithmetic_eq_zero_lem_46 _
  have hint := integrable_eq_lem_250 hm hμ
  have hsplit : ∫ c in Ioi 0, depth (convexMeasureDef_900 B₁) c μ =
      (∫ c in (0 : ℝ)..logDef_4 B₁, depth (convexMeasureDef_900 B₁) c μ) +
        ∫ c in Ioi (logDef_4 B₁), depth (convexMeasureDef_900 B₁) c μ := by
    rw [intervalIntegral.integral_of_le h_step_hyp_61992.le, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi h_step_hyp_61992.le)),
      Ioc_union_Ioi_eq_Ioi h_step_hyp_61992.le]
  have h_le_hyp_11524 : 0 ≤ ∫ c in Ioi (logDef_4 B₁), depth (convexMeasureDef_900 B₁) c μ :=
    setIntegral_nonneg measurableSet_Ioi (fun c _ => core_arithmetic_eq_zero_lem_46 c)
  have h_le_hyp_4298 := integral_le_of_log_lem (by linarith : (1 : ℝ) ≤ convexMeasureDef_900 B₁) hμ h_log_hyp_380
  have h_le_hyp_7034 := integral_eq_lem_12 hm hμ
  rw [← abs_le_lem_2266 μ] at h_le_hyp_7034
  have hsum : ∑ a ∈ Finset.Icc 1 A, depth (convexMeasureDef_900 B₁) (IsAbsSumLePred4 B₁ A a) μ / μ = T / μ := by
    rw [← Finset.sum_div, sum_mem_lem_838]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF, IsAbsSumLePred4, h_step_hyp_23056]
    congr 1; push_cast; ring
  rw [hsum]
  have artin_galois_exists_of_submodule_matrix_lem : min 1 (1 / μ) = min μ 1 / μ := by rw [← min_div_div_right hμ.le, div_self hμ.ne']
  have h_step_hyp_40776 : (convexMeasureDef_900 B₁ : ℝ) * logDef_4 B₁ / A = convexMeasureDef_900 B₁ * h := by rw [h_step_hyp_23056]; ring
  rw [artin_galois_exists_of_submodule_matrix_lem, h_step_hyp_40776]
  have h_eq_hyp_322 : |h * T - μ * ((convexMeasureDef_900 B₁ : ℝ) / 96 * convexMeasureDef_168 μ)| ≤
      (1 + convexMeasureDef_900 B₁ * h) * min μ 1 := by
    have e : μ * ((convexMeasureDef_900 B₁ : ℝ) / 96 * convexMeasureDef_168 μ) = ∫ c in Ioi 0, depth (convexMeasureDef_900 B₁) c μ := by
      rw [h_le_hyp_7034]; ring
    rw [e, hsplit, abs_le]
    have hp : 0 ≤ (convexMeasureDef_900 B₁ : ℝ) * h * min μ 1 := by positivity
    have h_step_hyp_9692 : h * F 0 ≤ h * ((convexMeasureDef_900 B₁ : ℝ) * min μ 1 / 8) := mul_le_mul_of_nonneg_left hF0 hh
    have h_le_hyp_10600 : 0 ≤ h * F A := mul_nonneg hh h_mem_hyp_3406
    have e2 : h * (T + F 0 - F A) = h * T + h * F 0 - h * F A := by ring
    have matrix_linear_eq_lem_9940 : (1 + (convexMeasureDef_900 B₁ : ℝ) * h) * min μ 1 = min μ 1 + (convexMeasureDef_900 B₁ : ℝ) * h * min μ 1 := by ring
    have matrix_linear_eq_lem_662 : h * ((convexMeasureDef_900 B₁ : ℝ) * min μ 1 / 8) = (convexMeasureDef_900 B₁ : ℝ) * h * min μ 1 / 8 := by ring
    rw [matrix_linear_eq_lem_9940]
    constructor <;> linarith
  have matrix_linear_eq_lem_8308 : h * (T / μ) - (convexMeasureDef_900 B₁ : ℝ) / 96 * convexMeasureDef_168 μ =
      (h * T - μ * ((convexMeasureDef_900 B₁ : ℝ) / 96 * convexMeasureDef_168 μ)) / μ := by
    field_simp
  rw [matrix_linear_eq_lem_8308, abs_div, abs_of_pos hμ, mul_div_assoc']
  exact div_le_div_of_nonneg_right h_eq_hyp_322 hμ.le

theorem abs_sum_le_lem_88 {B₁ A : ℕ} (hB₁ : 2 ≤ B₁) (hA : convexMeasureDef_900 B₁ ≤ A) {μ : ℝ}
    (hμ : 0 < μ) :
    |logDef_4 B₁ / A * ∑ a ∈ Finset.Icc 1 A, (artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) μ : ℝ) -
        convexMeasureDef_900 B₁ / 96 * convexMeasureDef_168 μ| ≤ 7 * logDef_4 B₁ + 1 := by
  have h_le_hyp_7274 := convex_measure_le_lem_3104 hB₁
  have h_step_hyp_28524 : (convexMeasureDef_900 B₁ : ℝ) ≤ A := by exact_mod_cast hA
  have hA' : (0 : ℝ) < A := by linarith
  have h_ne_zero_hyp_1368 : 0 < A := by exact_mod_cast hA'
  have h_step_hyp_61992 := convex_measure_lt_lem_278 hB₁
  have key := abs_sum_le_lem_52 hB₁ h_ne_zero_hyp_1368 hμ
  have h_abs_hyp_36 : ∀ a ∈ Finset.Icc 1 A,
      depth (convexMeasureDef_900 B₁) (IsAbsSumLePred4 B₁ A a) μ / μ ≤ artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) μ ∧
        (artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) μ : ℝ) ≤ depth (convexMeasureDef_900 B₁) (IsAbsSumLePred4 B₁ A a) μ / μ + 6 := by
    intro a _
    have hc : 0 ≤ IsAbsSumLePred4 B₁ A a := by unfold IsAbsSumLePred4; positivity
    have h1 := convex_measure_le_lem_1082 hB₁ hc hμ
    have h2 := convex_measure_le_lem_354 hB₁ hc hμ
    constructor
    · rw [div_le_iff₀ hμ]; linarith
    · rw [div_add' _ _ _ hμ.ne', le_div_iff₀ hμ]; linarith
  set PolynomialRingsNs1632 := ∑ a ∈ Finset.Icc 1 A, depth (convexMeasureDef_900 B₁) (IsAbsSumLePred4 B₁ A a) μ / μ with h_step_hyp_15138
  set L := ∑ a ∈ Finset.Icc 1 A, (artinGaloisDef_40 B₁ (IsAbsSumLePred4 B₁ A a) μ : ℝ) with hL
  have hs1 : PolynomialRingsNs1632 ≤ L := Finset.sum_le_sum fun a ha => (h_abs_hyp_36 a ha).1
  have det_eq_lem_132 : L ≤ PolynomialRingsNs1632 + A * 6 := by
    have := Finset.sum_le_sum fun a ha => (h_abs_hyp_36 a ha).2
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at this
    exact this
  set Ω := logDef_4 B₁ with h_step_hyp_61076
  have hc1 : Ω / A * PolynomialRingsNs1632 ≤ Ω / A * L := mul_le_mul_of_nonneg_left hs1 (by positivity)
  have norm_le_lem_26 : Ω / A * L ≤ Ω / A * PolynomialRingsNs1632 + 6 * Ω := by
    have := mul_le_mul_of_nonneg_left det_eq_lem_132 (by positivity : 0 ≤ Ω / A)
    have e : Ω / A * (PolynomialRingsNs1632 + A * 6) = Ω / A * PolynomialRingsNs1632 + 6 * Ω := by field_simp
    linarith
  have h_eq_hyp_8824 : min 1 (1 / μ) ≤ 1 := min_le_left _ _
  have h_ne_zero_hyp_1110 : 0 ≤ min 1 (1 / μ) := le_min zero_le_one (by positivity)
  have h_step_hyp_29382 : (convexMeasureDef_900 B₁ : ℝ) * Ω / A ≤ Ω := by
    rw [div_le_iff₀ hA']; nlinarith
  have hE : (1 + (convexMeasureDef_900 B₁ : ℝ) * Ω / A) * min 1 (1 / μ) ≤ 1 + Ω := by
    have h0 : 0 ≤ (convexMeasureDef_900 B₁ : ℝ) * Ω / A := by positivity
    nlinarith
  rw [abs_le] at key ⊢
  constructor <;> linarith [key.1, key.2]

end AnalyticZeroFree.WittSubspaceNs8
