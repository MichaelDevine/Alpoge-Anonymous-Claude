module
public import Proofs.ConvexMeasure.ConeConvexMeasureMeasurablePart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1640LogLe236

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs
open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def primeAbsAbsDef (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => IsPrimeZmodLtPred4 n fun _ => lo
  | 2 => IsPrimeZmodLtPred4 n fun _ => hi

def absPrimeAbsDef_4 (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def primeAbsDef_6 (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def measurablePrimeAbsDef (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (matrixMatrixDef_4 p n a a + matrixMatrixDef_4 p n c c)
  | 1 => lo * AnalyticZeroFree.Cone.mass_2 p n a
  | 2 => hi * AnalyticZeroFree.Cone.mass_2 p n c + ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p

theorem measurable_eq_lem_68 : MeasurableSet (matrix_linear_eq_lem_80 p) := by
  unfold matrix_linear_eq_lem_80
  exact measurableSet_Ioo

theorem integrable_abs_integral_eq_lem {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_mem_hyp_1680 : ∀ μ, f μ ≤ F) (h_le_hyp_13138 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (zmodDef_38 p) := by
  haveI := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast h_mem_hyp_1680 μ) (by exact_mod_cast h_le_hyp_13138 μ) (by positivity) (by positivity)

theorem integrable_measurable_integral_eq_lem {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_mem_hyp_1680 : ∀ μ, f μ ≤ F) (h_le_hyp_13138 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ) (zmodDef_38 p) :=
  integrable_abs_integral_eq_lem (hf.indicator measurable_eq_lem_68) (hg.indicator measurable_eq_lem_68)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (h_mem_hyp_1680 μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (h_le_hyp_13138 μ))

theorem log_le_of_measurable_lem_2 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (h_mem_hyp_1680 : ∀ μ, f μ ≤ F)
    (h_le_hyp_13138 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    primeIntegralPrimeDef p f g ≤ K * Real.log (hi / lo) := by
  haveI := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  unfold primeIntegralPrimeDef
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (zmodDef_38 p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂zmodDef_38 p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂zmodDef_38 p :=
        integral_mono (integrable_abs_integral_eq_lem hf hg h_mem_hyp_1680 h_le_hyp_13138) hint fun μ => h μ
    _ = (zmodDef_38 p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (AnalyticZeroFree.ConvexMeasureNs1640.log_le_lem_236 p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem log_le_lem_1626 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem integrable_eq_of_measurable_lem_2 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (zmodDef_38 p) := by
  haveI := PlacedTensorLiouville.MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem log_le_lem_1536 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) ≤ K := by
  have h_le_hyp_15048 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                           linarith
  have h_step_hyp_30462 : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := log_le_of_measurable_lem_2 (p := p) (hf.indicator measurable_eq_lem_68) (hg.indicator measurable_eq_lem_68) hcf hcg
    (K := K) K.2 h_le_hyp_15048 h_step_hyp_30462 (fun μ => by
      show (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ = 0 := by
          unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
          by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := log_le_lem_1626 h_le_hyp_15048 h_step_hyp_30462 hhi
  calc primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem convex_measure_eq_lem_1724 (σ : ℝ≥0) (m : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ • a + σ • c) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) +
            primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ • c) m + (σ • (a - c)) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      σ * (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m))) := by
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  have matrix_eq_lem_2602 := ha.1 m
  have polynomial_rings_eq_of_matrix_lem_166 := hc.1 m
  have mvpoly_poly_eq_lem_1986 : ∀ μ, (σ • a + σ • c) m μ ≤ σ * MatrixLinearNs1932 + σ * MatrixLinearNs2072 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (h_step_hyp_42998 m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have polynomial_rings_eq_lem_4406 : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * MatrixLinearNs2072 + σ * MatrixLinearNs1932 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (h_step_hyp_42998 m μ)) zero_le)
  have core_arithmetic_le_lem_4728 : Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ • a + σ • c) m) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m) μ) (zmodDef_38 p) :=
    integrable_measurable_integral_eq_lem (p := p) ((matrix_eq_lem_2602.const_smul σ).add (polynomial_rings_eq_of_matrix_lem_166.const_smul σ)) polynomial_rings_eq_of_matrix_lem_166 mvpoly_poly_eq_lem_1986 (hBc m)
  have core_arithmetic_le_lem_2850 : Integrable (fun μ => (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m) μ)
      (zmodDef_38 p) :=
    integrable_measurable_integral_eq_lem (p := p) ((polynomial_rings_eq_of_matrix_lem_166.const_smul σ).add ((matrix_eq_lem_2602.sub polynomial_rings_eq_of_matrix_lem_166).const_smul σ)) (matrix_eq_lem_2602.sub polynomial_rings_eq_of_matrix_lem_166) polynomial_rings_eq_lem_4406
    (fun μ => tsub_le_self.trans (h_step_hyp_42998 m μ))
  have core_arithmetic_le_lem_3670 := integrable_measurable_integral_eq_lem (p := p) matrix_eq_lem_2602 matrix_eq_lem_2602 (h_step_hyp_42998 m) (h_step_hyp_42998 m)
  have core_arithmetic_le_lem_3792 := integrable_measurable_integral_eq_lem (p := p) polynomial_rings_eq_of_matrix_lem_166 polynomial_rings_eq_of_matrix_lem_166 (hBc m) (hBc m)
  unfold primeIntegralPrimeDef
  rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_add core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · have hca := (hac m μ hμ).1
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem convex_measure_eq_lem_2930 {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ => lo)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) +
            primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min lo μ.toNNReal)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      lo * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) := by
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  have matrix_eq_lem_2602 := ha.1 m
  have polynomial_rings_eq_of_matrix_lem_166 := hc.1 m
  have core_arithmetic_le_lem_4728 := integrable_measurable_integral_eq_lem (p := p) (measurable_const (a := lo)) polynomial_rings_eq_of_matrix_lem_166 (fun _ => le_rfl) (hBc m)
  have core_arithmetic_le_lem_2850 := integrable_measurable_integral_eq_lem (p := p) (measurable_const.min measurable_real_toNNReal) (matrix_eq_lem_2602.sub polynomial_rings_eq_of_matrix_lem_166)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (h_step_hyp_42998 m μ))
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · have hca := (hac m μ hμ).1
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have artin_galois_exists_of_submodule_matrix_lem : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [artin_galois_exists_of_submodule_matrix_lem, NNReal.coe_sub hca]
      ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem integral_eq_lem_422 {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun _ => hi)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) +
            primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (fun μ : ℝ => min hi μ.toNNReal)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      hi * primeIntegralPrimeDef_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) + ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p := by
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  have matrix_eq_lem_2602 := ha.1 m
  have polynomial_rings_eq_of_matrix_lem_166 := hc.1 m
  have core_arithmetic_le_lem_4728 := integrable_measurable_integral_eq_lem (p := p) (measurable_const (a := hi)) polynomial_rings_eq_of_matrix_lem_166 (fun _ => le_rfl) (hBc m)
  have core_arithmetic_le_lem_2850 := integrable_measurable_integral_eq_lem (p := p) (measurable_const.min measurable_real_toNNReal) (matrix_eq_lem_2602.sub polynomial_rings_eq_of_matrix_lem_166)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (h_step_hyp_42998 m μ))
  have core_arithmetic_le_lem_3670 : Integrable (fun μ => (hi : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m) μ) (zmodDef_38 p) :=
    (integrable_eq_of_measurable_lem_2 (polynomial_rings_eq_of_matrix_lem_166.indicator measurable_eq_lem_68).coe_nnreal_real MatrixLinearNs2072 fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have core_arithmetic_le_lem_3792 : Integrable ((matrix_linear_eq_lem_80 p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (zmodDef_38 p) := by
    refine integrable_eq_of_measurable_lem_2 ((((matrix_eq_lem_2602.coe_nnreal_real).sub polynomial_rings_eq_of_matrix_lem_166.coe_nnreal_real).mul measurable_id).indicator
      measurable_eq_lem_68) ((MatrixLinearNs1932 + MatrixLinearNs2072) * p) fun μ => ?_
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold matrix_linear_eq_lem_80 at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ MatrixLinearNs1932 + MatrixLinearNs2072 := by
        rw [abs_le]
        have := h_step_hyp_42998 m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ MatrixLinearNs1932 by exact_mod_cast h_step_hyp_42998 m μ), (show (c m μ : ℝ) ≤ MatrixLinearNs2072 by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator measurable_eq_lem_68]
  unfold primeIntegralPrimeDef primeIntegralPrimeDef_2
  rw [← integral_add core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, ← integral_const_mul, ← integral_add core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792]
  congr 1
  funext μ
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold matrix_linear_eq_lem_80 at h
        exact h
    simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have artin_galois_exists_of_submodule_matrix_lem : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [artin_galois_exists_of_submodule_matrix_lem, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) (hac : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (polynomial_rings_lt_lem_106 : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc polynomial_rings_lt_lem_106 hlo hlh hhi hsupp in
theorem sum_le_of_measurable_lem {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) ≤ K :=
  log_le_lem_1536 (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (polynomial_rings_lt_lem_106 m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc polynomial_rings_lt_lem_106 hlo hlh hhi hsupp in
theorem sum_le_lem_1506 : matrixMatrixDef_4 p n (a - c) (a - c) ≤ n := by
  unfold matrixMatrixDef_4
  calc ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a - c) i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := sum_le_of_measurable_lem (p := p) ha hc polynomial_rings_lt_lem_106 hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (polynomial_rings_lt_lem_106 i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem measurable_le_lem_18 (j : Fin 3) (m : ℕ) : Measurable (primeAbsDef_6 σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include polynomial_rings_lt_lem_106 hσ hlh in
theorem core_arithmetic_le_lem_5614 (j : Fin 3) (m : ℕ) (μ : ℝ) : primeAbsDef_6 σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (polynomial_rings_lt_lem_106 m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp in
theorem sum_le_lem_1524 (j : Fin 3) :
    ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeAbsDef_6 σ lo hi a c j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeAbsDef_6 σ lo hi a c j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          sum_le_of_measurable_lem (p := p) ha hc polynomial_rings_lt_lem_106 hlo hlh hhi hsupp (measurable_le_lem_18 ha hc j m) (core_arithmetic_le_lem_5614 polynomial_rings_lt_lem_106 hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem sum_mem_lem_1692 (j : Fin 3) :
    matrixMatrixDef_4 p n (primeAbsAbsDef n σ lo hi a j + absPrimeAbsDef_4 σ c j) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absPrimeAbsDef_4 σ c j m + primeAbsDef_6 σ lo hi a c j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      measurablePrimeAbsDef p n σ lo hi a c j := by
  fin_cases j
  · show matrixMatrixDef_4 p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((σ • c) m + (σ • (a - c)) m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      σ * (matrixMatrixDef_4 p n a a + matrixMatrixDef_4 p n c c)
    unfold matrixMatrixDef_4
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => convex_measure_eq_lem_1724 ha hc hac σ m
  · show matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) = lo * AnalyticZeroFree.Cone.mass_2 p n a
    unfold matrixMatrixDef_4 AnalyticZeroFree.Cone.mass_2
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (IsPrimeZmodLtPred4 n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [IsPrimeZmodLtPred4, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact convex_measure_eq_lem_2930 ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show matrixMatrixDef_4 p n (IsPrimeZmodLtPred4 n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) =
      hi * AnalyticZeroFree.Cone.mass_2 p n c + ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((a m μ : ℝ) - c m μ) * μ ∂zmodDef_38 p
    unfold matrixMatrixDef_4 AnalyticZeroFree.Cone.mass_2
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (IsPrimeZmodLtPred4 n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [IsPrimeZmodLtPred4, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact integral_eq_lem_422 ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp in
theorem sum_le_lem_234 (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    measurablePrimeAbsDef p n σ lo hi a c j - ε * (n * hi) ≤
      matrixMatrixDef_4 p n (primeAbsAbsDef n σ lo hi a j + absPrimeAbsDef_4 σ c j) c +
        ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absPrimeAbsDef_4 σ c j m + primeAbsDef_6 σ lo hi a c j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeAbsDef_6 σ lo hi a c j m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m - c m)) := by
  rw [sum_mem_lem_1692 ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (sum_le_lem_1524 ha hc polynomial_rings_lt_lem_106 hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end ArtinDedekindLSeries.PolynomialRingsNs34.ConvexMeasurePairNs
