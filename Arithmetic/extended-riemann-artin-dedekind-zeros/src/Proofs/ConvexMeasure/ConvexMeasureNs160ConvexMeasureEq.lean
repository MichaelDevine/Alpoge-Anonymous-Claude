module
public import Proofs.ConvexMeasure.ConvexMeasureNs1018ConvexMeasureZmod
public import Proofs.ConvexMeasure.CoreArithmeticNs2430ZmodZmod206

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs160
open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_202 {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = b m μ) (E : towerBound → ZMod (p ^ n)) :
    primeZmodDef_20 S n a E = primeZmodDef_20 S n b E := by
  unfold primeZmodDef_20
  congr 1
  funext m
  congr 1
  funext μ
  simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
theorem convex_measure_eq_of_zmod_lem_32 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    zmodDef_164 S n a c E₁ E₂ v = zmodDef_164 S n b e E₁ E₂ v := by
  have h1 : primeZmodDef_20 S n a = primeZmodDef_20 S n b := funext (convex_measure_eq_of_zmod_lem_202 S hab)
  have h2 : primeZmodDef_20 S n c = primeZmodDef_20 S n e := funext (convex_measure_eq_of_zmod_lem_202 S hce)
  simp only [zmodDef_164, h1, h2]

theorem integral_prop_of_integrable_lem {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (h_step_hyp_46682 : Integrable (fun μ => A μ * A μ) m) (h_step_hyp_31332 : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (h_step_hyp_26376 : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have core_arithmetic_le_lem_4728 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (h_step_hyp_46682.add h_step_hyp_31332).const_mul _
  have core_arithmetic_le_lem_2850 : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have core_arithmetic_le_lem_5274 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := core_arithmetic_le_lem_4728.sub core_arithmetic_le_lem_2850
  have core_arithmetic_le_lem_3670 : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := h_step_hyp_26376.const_mul _
  rw [integral_add core_arithmetic_le_lem_5274 core_arithmetic_le_lem_3670, integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add h_step_hyp_46682 h_step_hyp_31332] at e
  linear_combination e

omit [W.IsDense] in
theorem convex_measure_eq_lem_7170 {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (t : ℝ≥0) : ConvexMeasureNs1910 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem card_eq_of_zmod_lem_8 (hW : IsConvexMeasureIffPred8) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * primePrimeDef_20 p n a c - 2 * N.card * sumIntegralZmodDef_2 p n a c +
        2 * (N.card : ℝ) ^ 2 * matrixMatrixDef_4 p n (IsCardLePred66 N.card a c) (IsCardLePred66 N.card a c) := by
  have IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) (fun _ : towerBound => ()) := ConvexMeasureNs72.convex_measure_eq_lem_6748 hE.1
  have hy : ∀ v ∈ N, ConvexMeasureConeNs2 (fun _ : towerBound => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using h
  have hs := convex_measure_prop_of_card_zmod_lem_4 S hW ha hc hac hk hd hE IsConvexMeasureExistsPred82 hy s
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662] at hs
  rw [hs, CoreArithmeticNs3666.convex_measure_eq_lem_6884, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_step_hyp_5224
  set t := IsCardLePred66 N.card a c with h_step_hyp_45322
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by
    rw [h_step_hyp_5224]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := card_eq_zero_lem_56 (N := N) hW ha hc hac hk hd
  have hA := convex_measure_prop_lem_1662 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := convex_measure_prop_lem_330 (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • sumZmodZmodDef_18 N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • primeSumZmodDef_8 N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : ConvexMeasureNs1910 n b₁ := convex_measure_eq_lem_7170 hA _
  have hB₂ : ConvexMeasureNs1910 n b₂ := convex_measure_eq_lem_7170 hC _
  have e₁ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have val_fld_2332 : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (ConvexMeasureNs1982.measurable_lt_lem_16 hW hμ)
    simp only [h_step_hyp_45322, IsCardLePred66]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := val_fld_2332 i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have hX : zmodDef_164 S n (a - t) (c + t) E₁ E₂ s = zmodDef_164 S n b₁ b₂ E₁ E₂ s :=
    convex_measure_eq_of_zmod_lem_32 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_310 S hB₁ hB₂ hE s]
  have core_arithmetic_eq_lem_1694 : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_step_hyp_5224]
  rw [core_arithmetic_eq_lem_1694]
  simp only [primePrimeDef_20, sumIntegralZmodDef_2, matrixMatrixDef_4, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₁ i) μ : ℝ) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₂ i) μ : ℝ) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (matrix_linear_eq_lem_80 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ * (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ - AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · have hμ0 : 0 < μ := lt_trans one_pos (ConvexMeasureNs1982.measurable_lt_lem_16 hW hμ)
      simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, h_step_hyp_45322, IsCardLePred66]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have pa := (convex_measure_eq_lem_460 (p := p) ha i).1
  have pc := (convex_measure_eq_lem_460 (p := p) hc i).1
  have pb₁ := (convex_measure_eq_lem_460 (p := p) hB₁ i).1
  have pb₂ := (convex_measure_eq_lem_460 (p := p) hB₂ i).1
  have h_eq_hyp_5594 := core_arithmetic_le_lem_102 pa pa
  have h_eq_hyp_5648 := core_arithmetic_le_lem_102 pc pc
  have h_eq_hyp_8638 := core_arithmetic_le_lem_102 pb₁ pb₁
  have h_eq_hyp_7544 := core_arithmetic_le_lem_102 pb₂ pb₂
  have h_eq_hyp_7604 := core_arithmetic_le_lem_102 pa pb₁
  have h_eq_hyp_8884 := core_arithmetic_le_lem_102 pa pc
  have h_mvpoly_poly_hyp_34 := core_arithmetic_le_lem_102 pb₁ pa
  have h_eq_hyp_3982 := core_arithmetic_le_lem_102 pb₁ pc
  have h_integrable_hyp_138 : Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ) (zmodDef_38 p) := by
    refine ((h_eq_hyp_5594.sub (h_eq_hyp_7604.const_mul 2)).add h_eq_hyp_8638).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have h_step_hyp_48996 : Integrable (fun μ => (matrix_linear_eq_lem_80 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (zmodDef_38 p) := by
    refine ((((h_eq_hyp_5594.sub h_eq_hyp_8884).sub h_mvpoly_poly_hyp_34).add h_eq_hyp_3982).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have matrix_linear_exists_lem_288 : ∀ μ, (N.card : ℝ) ^ 2 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₁ i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₁ i) μ +
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₂ i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ + (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c i) μ) -
        2 * N.card * (matrix_linear_eq_lem_80 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integral_prop_of_integrable_lem (m := zmodDef_38 p) (N.card : ℝ) h_eq_hyp_5594 h_eq_hyp_5648 h_eq_hyp_8638 h_eq_hyp_7544 h_integrable_hyp_138 h_step_hyp_48996 matrix_linear_exists_lem_288
  rw [← integral_indicator measurable_eq_lem_68]
  simp only [primeIntegralPrimeDef]
  linear_combination key

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasureNs160
