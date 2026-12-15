module
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticZmodPart2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ArtinDedekindLSeries.PolynomialRingsNs34
open AnalyticZeroFree PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

theorem core_arithmetic_prop_lem_3260 {k : ℕ} (D : ConvexMeasureNs2026.Data2 A.M k) {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ 19 / 10) {T₀ h_step_hyp_18052 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F)
    (hT : A.primeDef_126 P T₀ ⊞₂ A.primeDef_126 P h_step_hyp_18052 = 0)
    (hF : ∀ v, A.primeDef_126 P F₁ ⊞₂ A.primeDef_126 P (F₂ v) = A.primeDef_126 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : ConvexMeasureNs836 y R) (hx : ∀ v, ConvexMeasureNs836 (x v) R) {δ : ℝ} (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ)
    (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ) {α₁ α₂ b r : ℝ}
    (h₁ : α₁ ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - D.matrixLinearDef_38.matrix_linear_le_lem_12)
    (h₂ : ∀ v : Fin 2, α₂ ≤ D.matrixLinearDef_38.matrixDef_630 (convexMeasureDef_306 ((v : ℕ) : ℤ)) (x v) R) (hb : -b ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (hr : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ r) :
    ∑ v : ZMod P, CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤
      20 * max ((hi : ℝ) * b - α₁ - (hi / lo : ℝ) * α₂ + (1 + (hi / lo : ℝ)) * δ * r) 0 := by
  classical
  set κ : ℝ := (hi / lo : ℝ) with h_step_hyp_39250
  have h_step_hyp_56588 : (0 : ℝ) < lo := by exact_mod_cast hlo
  have h_le_hyp_5262 : 0 ≤ κ := div_nonneg (NNReal.coe_nonneg hi) h_step_hyp_56588.le
  have h_step_hyp_12678 : κ * lo = hi := by rw [h_step_hyp_39250]; field_simp
  have hr0 : 0 ≤ r := le_trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) hr
  set o' : ℝ := (hi : ℝ) * b - α₁ - κ * α₂ + (1 + κ) * δ * r with ho'
  have key : ∀ v' : Fin 2, ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q ≤ κ * CoreArithmeticNs28 P D.matrixLinearDef_38 ((((v' : ℕ) : ℤ)) : ZMod P) q + o' := by
    intro v'
    set p : PrimeZmodPrimeStruct P × PrimeZmodPrimeStruct P := (convexMeasureDef_372 P ((((v' : ℕ) : ℤ)) : ZMod P), 1) with h_step_hyp_616
    have hp : p ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    set H := coreArithmeticDef_1612 P D.matrixLinearDef_38 p with hH
    have hp' : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have h_le_hyp_10888 : norm_integral_eq_of_measurable_lem H ≤ r := by
      have h_step_hyp_28838 := core_arithmetic_eq_lem_11348 P D.matrixLinearDef_38 hp hp'
      have h1 : norm_integral_eq_of_measurable_lem H ^ 2 = norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 := by
        rw [FilteredRingGrading.integral_eq_lem_364, FilteredRingGrading.integral_eq_lem_364, hH, h_step_hyp_28838]
      have ha := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 H
      have hb' := CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1))
      nlinarith
    have hI := zmod_le_of_sum_lem P D.matrixLinearDef_38 hy q hp
    have h_step_hyp_47430 := zmod_le_lem_50 P D.matrixLinearDef_38 ((v' : ℕ) : ℤ) (hx v') hq
    have hpos := sum_le_lem_520 P D hp h_step_hyp_18052
    have h_mem_hyp_1012 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (A.primeDef_126 P T₀) (A.primeDef_126 P h_step_hyp_18052)
    rw [hT, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] at h_mem_hyp_1012
    have h_eq_hyp_5354 := CoreArithmeticNs3666.convex_measure_le_lem_3684 H (A.primeDef_126 P F₁) (A.primeDef_126 P (F₂ v'))
    rw [hF v'] at h_eq_hyp_5354
    have hy1 : |tensorLiouvilleDef_126 H (A.primeDef_126 P y) - tensorLiouvilleDef_126 H (A.primeDef_126 P (hi • F₁))| ≤ norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P y) (A.primeDef_126 P (hi • F₁)) :=
      CoreArithmeticNs3666.abs_le_lem_896 _ _ _
    have hx1 : |tensorLiouvilleDef_126 H (A.primeDef_126 P (x v')) - tensorLiouvilleDef_126 H (A.primeDef_126 P (lo • F₂ v'))| ≤
        norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P (x v')) (A.primeDef_126 P (lo • F₂ v')) := CoreArithmeticNs3666.abs_le_lem_896 _ _ _
    have hdy : dist (A.primeDef_126 P y) (A.primeDef_126 P (hi • F₁)) ≤ δ := le_trans (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P _ _) h_step_hyp_37684
    have hdx : dist (A.primeDef_126 P (x v')) (A.primeDef_126 P (lo • F₂ v')) ≤ δ :=
      le_trans (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_le_lem_2554 P _ _) (hxd v')
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hy1
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hdy
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320, CoreArithmeticNs3666.convex_measure_eq_lem_5064] at hx1
    rw [MatrixLinearNs110.convex_measure_eq_lem_6320] at hdx
    have hny : norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P y) (hi • A.primeDef_126 P F₁) ≤ r * δ :=
      mul_le_mul h_le_hyp_10888 hdy dist_nonneg hr0
    have hnx : norm_integral_eq_of_measurable_lem H * dist (A.primeDef_126 P (x v')) (lo • A.primeDef_126 P (F₂ v')) ≤ r * δ :=
      mul_le_mul h_le_hyp_10888 hdx dist_nonneg hr0
    have hy2 := (abs_le.1 hy1).2
    have hx2 := (abs_le.1 hx1).2
    have hc : (lo : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v')) ≥ α₂ - CoreArithmeticNs28 P D.matrixLinearDef_38 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ := by
      have := h₂ v'; linarith
    have hc' : (hi : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v')) ≥
        κ * (α₂ - CoreArithmeticNs28 P D.matrixLinearDef_38 ((((v' : ℕ) : ℤ)) : ZMod P) q - r * δ) := by
      have := mul_le_mul_of_nonneg_left hc h_le_hyp_5262
      rw [← h_step_hyp_12678]; nlinarith [this]
    have hbt : tensorLiouvilleDef_126 H (A.primeDef_126 P T₀) ≤ b := by linarith
    have ha : (hi : ℝ) * tensorLiouvilleDef_126 H (A.primeDef_126 P F₁) ≤ (hi : ℝ) * (b - tensorLiouvilleDef_126 H (A.primeDef_126 P (F₂ v'))) :=
      mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg hi)
    rw [ho']
    nlinarith [h₁, hI, h_step_hyp_47430, hy2, hny, hc', ha]
  have linear_recurrence_eq_lem_476 : ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q ≤ κ * CoreArithmeticNs28 P D.matrixLinearDef_38 0 q + o' := by simpa using key 0
  have linear_recurrence_eq_lem_486 : ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q ≤ κ * CoreArithmeticNs28 P D.matrixLinearDef_38 1 q + o' := by simpa using key 1
  have matrix_linear_le_lem_662 : (0 : ZMod P) ≠ 1 := by
    haveI : Fact (1 < (P : ℕ)) := ⟨P.2.one_lt⟩
    exact zero_ne_one
  have h_eq_hyp_1790 : CoreArithmeticNs28 P D.matrixLinearDef_38 0 q + CoreArithmeticNs28 P D.matrixLinearDef_38 1 q ≤ ∑ w, CoreArithmeticNs28 P D.matrixLinearDef_38 w q := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({0, 1} : Finset (ZMod P)))
      (fun w _ _ => mono_zmod_le_lem P D.matrixLinearDef_38 w q)
    rwa [Finset.sum_pair matrix_linear_le_lem_662] at this
  have hm0 := mono_zmod_le_lem P D.matrixLinearDef_38 0 q
  have hm1 := mono_zmod_le_lem P D.matrixLinearDef_38 1 q
  have hmax : o' ≤ max o' 0 := le_max_left _ _
  rcases le_total (CoreArithmeticNs28 P D.matrixLinearDef_38 0 q) (CoreArithmeticNs28 P D.matrixLinearDef_38 1 q) with h | h
  · have := mul_le_mul_of_nonneg_right h_eq_hyp_4880 hm0
    linarith
  · have := mul_le_mul_of_nonneg_right h_eq_hyp_4880 hm1
    linarith

theorem core_arithmetic_prop_lem_756 {k : ℕ} (hk : 1 ≤ k) (D : ConvexMeasureNs2026.Data2 A.M k) (h_step_hyp_7600 : ConvexMeasureNs2026.Data2 A.M (k + 1))
    (CoreArithmeticNs1746 : Fin 2 → ConvexMeasureNs2026.Data2 A.M (k + 1))
    (hgi : ∀ w : Fin k, h_step_hyp_7600.g w.castSucc = D.g w) (hzi : ∀ w : Fin k, h_step_hyp_7600.z w.castSucc = D.z w)
    (h_integrable_hyp_56 : ∀ w : Fin k, h_step_hyp_7600.R w.castSucc = D.R w)
    (h_step_hyp_15664 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).g w.castSucc = D.g w) (witt_subspace_prop_lem_538 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).z w.castSucc = D.z w)
    (h_supp_mem_hyp_58 : ∀ v (w : Fin k), (CoreArithmeticNs1746 v).R w.castSucc = D.R w)
    {lo hi : ℝ≥0} (hlo : 0 < lo) (hlh : lo ≤ hi) (h_eq_hyp_4880 : (hi / lo : ℝ) ≤ 19 / 10)
    {T₀ h_step_hyp_18052 F₁ : A.M.F} (F₂ : Fin 2 → A.M.F) (hT : A.primeDef_126 P T₀ ⊞₂ A.primeDef_126 P h_step_hyp_18052 = 0)
    (hF : ∀ v, A.primeDef_126 P F₁ ⊞₂ A.primeDef_126 P (F₂ v) = A.primeDef_126 P T₀) {R q : ℕ} (hq : 2 * R ≤ q) {y : A.M.F}
    (x : Fin 2 → A.M.F) (hy : ConvexMeasureNs836 y R) (hx : ∀ v, ConvexMeasureNs836 (x v) R)
    (h_step_hyp_22532 : h_step_hyp_7600.g (Fin.last k) = matrixDef_26 OnePoint.infty) (h_step_hyp_7002 : h_step_hyp_7600.z (Fin.last k) = y)
    (h_mem_hyp_2112 : h_step_hyp_7600.R (Fin.last k) = R)
    (hgl : ∀ v : Fin 2, (CoreArithmeticNs1746 v).g (Fin.last k) = convexMeasureDef_306 ((v : ℕ) : ℤ)) (h_log_height_finrank_le_hyp : ∀ v, (CoreArithmeticNs1746 v).z (Fin.last k) = x v)
    (h_step_hyp_27298 : ∀ v, (CoreArithmeticNs1746 v).R (Fin.last k) = R)
    {δ : ℝ} (h_step_hyp_37684 : dist y (hi • F₁) ≤ δ) (hxd : ∀ v, dist (x v) (lo • F₂ v) ≤ δ)
    {MatrixLinearNs814 D₁ m₁ m₂ err : ℝ} (h_sum_hyp_8 : 0 ≤ err)
    (hz : ∀ w, (k : ℝ) ^ 2 * norm_integral_eq_of_measurable_lem (D.z w) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs814 + err)
    (hh : norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * MatrixLinearNs814 - 2 * k * D₁ + err)
    (hinf : (k : ℝ) ^ 2 * MatrixLinearNs814 + 2 * k * hi * m₁ - err ≤ norm_integral_eq_of_measurable_lem (h_step_hyp_7600.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2)
    (core_arithmetic_eq_lem_15176 : ∀ v, (k : ℝ) ^ 2 * MatrixLinearNs814 - 2 * k * D₁ + 2 * k * lo * m₂ - err ≤ norm_integral_eq_of_measurable_lem ((CoreArithmeticNs1746 v).matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ^ 2)
    (hb : -(k * hi * (m₁ + m₂)) - err ≤ hi * ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052)
    (h_step_hyp_18182 : norm_integral_eq_of_measurable_lem y ^ 2 ≤ err) (hxn : ∀ v, norm_integral_eq_of_measurable_lem (x v) ^ 2 ≤ err) (hδ : δ * norm_integral_eq_of_measurable_lem (D.matrixLinearDef_38.convex_measure_eq_lem_120 (0, 1)) ≤ err) :
    ∑ v : ZMod P, CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ 300 * err := by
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
  have h_le_hyp_3794 : D.matrixLinearDef_38.matrix_linear_le_lem_12 ≤ ((k : ℝ) ^ 2 * MatrixLinearNs814 + err - r ^ 2) / 2 := by
    have : (k : ℝ) ^ 2 * (MatrixLinearNs814 + err / (k : ℝ) ^ 2) = (k : ℝ) ^ 2 * MatrixLinearNs814 + err := by field_simp
    rw [this] at matrix_linear_eq_lem_5466
    exact matrix_linear_eq_lem_5466
  have hci := matrix_linear_le_lem_2238 D h_step_hyp_7600 hgi hzi h_integrable_hyp_56 hp
  rw [h_step_hyp_22532, h_step_hyp_7002, h_mem_hyp_2112] at hci
  have h₁ : (k : ℝ) * hi * m₁ - 2 * err ≤ D.matrixLinearDef_38.matrixDef_630 (matrixDef_26 OnePoint.infty) y R - D.matrixLinearDef_38.matrix_linear_le_lem_12 := by
    nlinarith [hci, hinf, h_step_hyp_18182, h_le_hyp_3794]
  have h₂ : ∀ w : Fin 2, (k : ℝ) * lo * m₂ - 2 * err ≤ D.matrixLinearDef_38.matrixDef_630 (convexMeasureDef_306 ((w : ℕ) : ℤ)) (x w) R := by
    intro w
    have h_exp_le_hyp_16 := matrix_linear_le_lem_2238 D (CoreArithmeticNs1746 w) (h_step_hyp_15664 w) (witt_subspace_prop_lem_538 w) (h_supp_mem_hyp_58 w) hp
    rw [hgl w, h_log_height_finrank_le_hyp w, h_step_hyp_27298 w] at h_exp_le_hyp_16
    nlinarith [h_exp_le_hyp_16, core_arithmetic_eq_lem_15176 w, hxn w, hh]
  have hb' : -((k : ℝ) * (m₁ + m₂) + err / hi) ≤ ∑ w, tensorLiouvilleDef_126 (D.z w) h_step_hyp_18052 := by
    have : -((k : ℝ) * (m₁ + m₂) + err / hi) = (-(k * hi * (m₁ + m₂)) - err) / hi := by
      field_simp
      ring
    rw [this, div_le_iff₀ h_eq_hyp_1618]
    linarith [hb]
  have key := core_arithmetic_prop_lem_3260 P D hlo hlh h_eq_hyp_4880 F₂ hT hF hq x hy hx h_step_hyp_37684 hxd h₁ h₂ hb' le_rfl
  have hq' : (0 : ℝ) ≤ (hi / lo : ℝ) := by positivity
  have ho : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) - ((k : ℝ) * hi * m₁ - 2 * err) -
      (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) + (1 + (hi / lo : ℝ)) * δ * r ≤ 15 * err := by
    have e1 : (hi : ℝ) * ((k : ℝ) * (m₁ + m₂) + err / hi) = k * hi * (m₁ + m₂) + err := by
      field_simp
    have e2 : (hi / lo : ℝ) * ((k : ℝ) * lo * m₂ - 2 * err) = k * hi * m₂ - (hi / lo : ℝ) * (2 * err) := by
      field_simp
    rw [e1, e2]
    have : (1 + (hi / lo : ℝ)) * δ * r ≤ (1 + (hi / lo : ℝ)) * err := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hδ (by positivity)
    nlinarith [this, hq', h_sum_hyp_8, mul_le_mul_of_nonneg_right h_eq_hyp_4880 h_sum_hyp_8]
  calc ∑ v : ZMod P, CoreArithmeticNs28 P D.matrixLinearDef_38 v q ≤ 20 * max _ 0 := key
    _ ≤ 20 * (15 * err) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact max_le ho (by positivity)
    _ = 300 * err := by ring

end ArtinDedekindLSeries.PolynomialRingsNs34
