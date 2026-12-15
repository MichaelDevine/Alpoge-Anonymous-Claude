module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart13

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs794
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {E₁ E₂ : towerBound → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem convex_measure_le_lem_4150 {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem convex_measure_le_lem_3674 {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem measurable_integral_le_lem_2 : IsFiniteMeasure (zmodDef_38 p) := by
  constructor
  unfold zmodDef_38
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_prop_of_measurable_abs_lem_14 {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (zmodDef_38 p) :=
  haveI := measurable_integral_le_lem_2 (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem convex_measure_le_of_measurable_lem_4 {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (prop_fld_1140 : 0 ≤ δ')
    (h_subset_hyp_240 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (1 - δ') ≤ r / ((1 + δ') * lo) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ∧
      r / ((1 + δ') * lo) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) ≤ r * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (artinGaloisDef_1432 U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (artinGaloisDef_1432 U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(h_subset_hyp_240 hμ).1])]
      exact (h_subset_hyp_240 hμ).2
    · simp only [artinGaloisDef_1432, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (artinGaloisDef_1432 U μ : ℝ)) (zmodDef_38 p) :=
    integrable_prop_of_measurable_abs_lem_14 hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (artinGaloisDef_1432 U μ : ℝ) * artinGaloisDef_1432 U μ) (zmodDef_38 p) :=
    integrable_prop_of_measurable_abs_lem_14 (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (1 - δ') = ∫ μ, r * (artinGaloisDef_1432 U μ : ℝ) * (1 - δ') ∂zmodDef_38 p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) =
      ∫ μ, r / ((1 + δ') * lo) * ((artinGaloisDef_1432 U μ : ℝ) * artinGaloisDef_1432 U μ) ∂zmodDef_38 p := by
    rw [integral_const_mul]
    rfl
  have matrix_linear_eq_lem_9940 : r * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) = ∫ μ, r * (artinGaloisDef_1432 U μ : ℝ) ∂zmodDef_38 p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, matrix_linear_eq_lem_9940]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      have h_le_hyp_494 := (h_subset_hyp_240 hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      have h_le_hyp_494 := (h_subset_hyp_240 hμ).1
      have h_le_hyp_6454 := (h_subset_hyp_240 hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_6454 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

theorem convex_measure_prop_of_measurable_card_lem_22 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo δ' : ℝ} (hlo : 0 < lo)
    (prop_fld_1140 : 0 ≤ δ') (h_subset_hyp_240 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (core_arithmetic_eq_lem_15176 : v ∉ N') {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {h_step_hyp_35240 : ℝ → ℝ≥0} (h_lt_hyp_1686 : ∀ μ ∈ U, (h_step_hyp_35240 μ : ℝ) ≤ μ)
    (h_norm_le_hyp_98 : ∀ μ ∈ U, c m μ + h_step_hyp_35240 μ ≤ a m μ)
    (h_mem_hyp_3848 : (∃ t : ℝ≥0, ∀ μ ∈ matrix_linear_eq_lem_80 p, h_step_hyp_35240 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (artinGaloisDef_1432 U) +
        ((⨅ μ : U, h_step_hyp_35240 μ : ℝ≥0) : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_20 S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, h_step_hyp_35240 μ with h_step_hyp_7974
  set hi : ℝ := (1 + δ') * lo with h_step_hyp_49098
  have hhi : 0 < hi := by positivity
  have h_exp_hyp_76 : lo ≤ hi := by nlinarith
  have h_le_hyp_14594 : (r : ℝ) ≤ hi := convex_measure_le_lem_4150 hhi.le fun μ hμ => (h_lt_hyp_1686 μ hμ).trans (h_subset_hyp_240 hμ).2
  have hℓ : 0 ≤ primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have h_le_hyp_9002 : 0 ≤ (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases h_mem_hyp_3848 with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ matrix_linear_eq_lem_80 p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := convex_measure_le_lem_4150 (U := U) (f := h_step_hyp_35240) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have h_step_hyp_41694 : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (convex_measure_le_lem_3674 (f := h_step_hyp_35240) hμ)).trans (h_norm_le_hyp_98 μ hμ)
    refine le_trans ?_ (convex_measure_prop_of_measurable_card_lem_30 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF ha hc h_le_hyp_14594 hra h_step_hyp_41694)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact h_exp_hyp_76
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) prop_fld_1140,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key h_le_hyp_9002]
  · set θ : ℝ≥0 := r / hi.toNNReal with h_step_hyp_25090
    have h_cont_hyp_32 : (θ : ℝ) = r / hi := by
      rw [h_step_hyp_25090, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, h_cont_hyp_32, NNReal.coe_one, div_le_one hhi]
      exact h_le_hyp_14594
    have h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have h_le_hyp_494 := (h_subset_hyp_240 hμ).1
      have h_le_hyp_6454 := (h_subset_hyp_240 hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_cont_hyp_32, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left h_le_hyp_6454 r.coe_nonneg
      exact h1.trans ((convex_measure_le_lem_3674 hμ).trans (le_tsub_of_add_le_left (h_norm_le_hyp_98 μ hμ)))
    refine le_trans ?_ (convex_measure_prop_of_measurable_card_lem_10 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF ha hc hint hθ h_le_hyp_3642)
    obtain ⟨hX1, hX2⟩ := convex_measure_le_of_measurable_lem_4 (p := p) hU hlo prop_fld_1140 h_subset_hyp_240 r.coe_nonneg
    rw [← h_step_hyp_49098, ← h_cont_hyp_32] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with h_step_hyp_26032
    have val_fld_1424 : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * ((2 * n + 3) * δ') := mul_nonneg h_le_hyp_9002 (by positivity)
    have e : (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * F - (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * δ' * F ≤ (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg h_le_hyp_9002 prop_fld_1140) val_fld_1424
      have h5 : (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * δ' ≤ (r : ℝ) * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_le_hyp_9002
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end AnalyticZeroFree.Cone.ConvexMeasureNs794
