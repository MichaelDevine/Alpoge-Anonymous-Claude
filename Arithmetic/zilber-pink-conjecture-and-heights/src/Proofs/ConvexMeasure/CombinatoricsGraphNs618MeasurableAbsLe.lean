module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLe250
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.ConvexMeasureNs472
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.Cone.ConvexMeasureNs1652

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

theorem measurable_abs_le_lem : MeasurableSet (matrix_linear_eq_lem_80 p) := by
  unfold PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80
  exact measurableSet_Ioo

theorem abs_le_lem_2300 (x y x' y' : ℝ≥0) :
    |((x' - y' : ℝ≥0) : ℝ) - ((x - y : ℝ≥0) : ℝ)| ≤ |(x' : ℝ) - x| + |(y' : ℝ) - y| := by
  rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [abs_le]
  constructor <;> linarith [le_abs_self ((x' : ℝ) - x), neg_abs_le ((x' : ℝ) - x), le_abs_self ((y' : ℝ) - y),
    neg_abs_le ((y' : ℝ) - y)]

theorem abs_le_lem_1834 {x x' e s : ℝ} (hx : 0 ≤ x) (hx' : 0 ≤ x') (he : |x' - x| ≤ e) (hs : x' + x ≤ s) :
    |x' ^ 2 - x ^ 2| ≤ e * s := by
  rw [show x' ^ 2 - x ^ 2 = (x' - x) * (x' + x) by ring, abs_mul, abs_of_nonneg (add_nonneg hx' hx)]
  exact mul_le_mul he hs (add_nonneg hx' hx) ((abs_nonneg _).trans he)

theorem card_sum_le_lem_64 {f : OnePoint (ZMod p) → ℝ} {C : ℝ} (h : ∀ v ∈ N, f v ≤ C) :
    ∑ v ∈ N, f v ≤ N.card * C := by
  simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

theorem zmod_eq_of_cont_lem_4 (N : Finset (OnePoint (ZMod p))) :
    Continuous fun ω : OnePoint (ZMod p) → ℝ≥0 => zmodZmodDef_106 N ω := by
  refine (LipschitzWith.of_dist_le_mul (K := (N.card : ℝ≥0)) fun ω ω' => ?_).continuous
  rw [NNReal.dist_eq]
  refine (abs_sum_eq_zero_lem_14 N ω ω').trans ?_
  calc ∑ v ∈ N, |(ω v : ℝ) - ω' v| ≤ ∑ v ∈ N, dist ω ω' := Finset.sum_le_sum fun v _ => by
        rw [← NNReal.dist_eq]; exact dist_le_pi_dist ω ω' v
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

theorem measurable_prop_of_zmod_lem_4 {d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {m : ℕ} (hd : ∀ v, Measurable (d v m)) :
    Measurable (zmodZmodDef_270 N d m) := by
  unfold zmodZmodDef_270
  exact measurable_real_toNNReal.mul ((zmod_eq_of_cont_lem_4 N).measurable.comp
    (measurable_pi_iff.mpr fun v => (hd v).div measurable_real_toNNReal))

theorem sum_le_of_zmod_lem_42 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    (zmodZmodDef_270 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  unfold zmodZmodDef_270
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, NNReal.coe_zero]
    exact Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    have h := NNReal.coe_le_coe.mpr (sum_le_lem_710 N fun v => d v m μ / μ.toNNReal)
    simp only [NNReal.coe_sum, NNReal.coe_div, hμ'] at h
    rw [NNReal.coe_mul, hμ']
    refine (mul_le_mul_of_nonneg_left h hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by field_simp

theorem abs_sum_le_of_zmod_lem_4 (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(zmodZmodDef_270 N d' m μ : ℝ) - zmodZmodDef_270 N d m μ| ≤ ∑ v ∈ N, |(d' v m μ : ℝ) - d v m μ| := by
  unfold zmodZmodDef_270
  rcases le_or_gt μ 0 with hμ | hμ
  · rw [Real.toNNReal_of_nonpos hμ, zero_mul, zero_mul, sub_self, abs_zero]
    exact Finset.sum_nonneg fun v _ => abs_nonneg _
  · have hμ' : ((μ.toNNReal : ℝ≥0) : ℝ) = μ := Real.coe_toNNReal _ hμ.le
    rw [NNReal.coe_mul, NNReal.coe_mul, ← mul_sub, abs_mul, hμ', abs_of_pos hμ]
    refine (mul_le_mul_of_nonneg_left (abs_sum_eq_zero_lem_14 N _ _) hμ.le).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [NNReal.coe_div, hμ']
    rw [← sub_div, abs_div, abs_of_pos hμ]
    field_simp

theorem sum_mem_lem_2036 (m : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (sumZmodZmodDef_18 N a c m μ : ℝ) = ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) + sumZmodZmodDef_20 N (a - c) m μ) / 2 := by
  simp only [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  push_cast
  ring

theorem sum_mem_lem_960 (m : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    (primeSumZmodDef_8 N a c m μ : ℝ) = max ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - sumZmodZmodDef_20 N (a - c) m μ) 0 / 2 := by
  simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sum,
    NNReal.coe_add]
  norm_num

theorem integrable_eq_lem_52 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ μ ∈ matrix_linear_eq_lem_80 p, |f μ| ≤ C) :
    IntegrableOn f (matrix_linear_eq_lem_80 p) (zmodDef_38 p) :=
  IntegrableOn.of_bound (measure_lt_top _ _) hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurable_abs_le_lem fun μ hμ => by rw [Real.norm_eq_abs]; exact hC μ hμ)

theorem sum_le_lem_1090 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m μ, ∑ v ∈ N, (a v m μ : ℝ) ≤ B := by
  choose MatrixLinearNs1932 h_step_hyp_42998 using fun v => (ha v).2.1
  exact ⟨∑ v ∈ N, (MatrixLinearNs1932 v : ℝ), Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _,
    fun m μ => Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (h_step_hyp_42998 v m μ)⟩

theorem integrable_sum_le_lem (m : ℕ) (μ : ℝ) : ∑ v ∈ N, ((a - c) v m μ : ℝ) ≤ ∑ v ∈ N, (a v m μ : ℝ) :=
  Finset.sum_le_sum fun v _ => NNReal.coe_le_coe.mpr (by simp only [Pi.sub_apply]; exact tsub_le_self)

theorem integrable_eq_lem_154 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (m : ℕ) :
    IntegrableOn (fun μ => (zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := by
  obtain ⟨B, -, hB⟩ := sum_le_lem_1090 (N := N) ha
  have hd : ∀ v, Measurable ((a - c) v m) := fun v => ((ha v).1 m).sub ((hc v).1 m)
  refine integrable_eq_lem_52 (((measurable_prop_of_zmod_lem_4 hd).coe_nnreal_real.pow_const 2).sub
    ((measurable_eq_of_zmod_lem ha hc m).coe_nnreal_real.pow_const 2)) (B ^ 2) fun μ hμ => ?_
  have h0 := abs_le_lem_250 hμ
  have hs := (sum_le_of_zmod_lem_42 (N := N) (a - c) m μ).trans ((integrable_sum_le_lem m μ).trans (hB m μ))
  have hi := (sum_le_of_card_zmod_lem_2 (N := N) (a - c) m h0.le).trans ((integrable_sum_le_lem m μ).trans (hB m μ))
  have hs0 := NNReal.coe_nonneg (zmodZmodDef_270 N (a - c) m μ)
  have matrix_linear_eq_zero_lem_1390 := NNReal.coe_nonneg (sumZmodZmodDef_20 N (a - c) m μ)
  rw [abs_le]
  constructor <;> nlinarith

theorem convex_measure_le_of_abs_lem_36 {x k δ : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : |x| ≤ k * (2 * δ)) :
    x ^ 2 ≤ 4 * k ^ 2 * δ := by
  have h0 := abs_nonneg x
  have hx := sq_abs x
  have h2 : |x| ^ 2 ≤ (k * (2 * δ)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg k) hδ.le) (sub_nonneg.mpr hδ1)]

theorem log_le_of_prime_abs_lem {X X' : ℕ → ℝ → ℝ≥0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ((X' m μ : ℝ) - X m μ) ^ 2 ≤ C) :
    finrankSubmoduleLogDef p n X' X ≤ n * (C * (zmodDef_38 p).real Set.univ) := by
  unfold finrankSubmoduleLogDef
  refine (Finset.sum_le_sum fun m _ => ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  unfold primeIntegralPrimeDef_4
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
    exact h m μ hμ
  · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ, hC]

theorem integral_exists_lem (f : ℝ → ℝ≥0) : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) = ∫ μ in matrix_linear_eq_lem_80 p, (f μ : ℝ) ^ 2 ∂zmodDef_38 p := by
  unfold primeIntegralPrimeDef AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [← integral_indicator measurable_abs_le_lem]
  congr 1
  funext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem h, pow_two]
  · simp [Set.indicator_of_notMem h]

theorem abs_zmod_le_lem_16 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, ConvexMeasureNs1910 n (a' v)) →
      (∀ v, ConvexMeasureNs1910 n (c' v)) → (∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |primeZmodDef_24 p n N a' c' - primeZmodDef_24 p n N a c| ≤ K * δ ∧
        finrankSubmoduleLogDef p n (sumZmodZmodDef_18 N a' c') (sumZmodZmodDef_18 N a c) ≤ K * δ ∧ finrankSubmoduleLogDef p n (primeSumZmodDef_8 N a' c') (primeSumZmodDef_8 N a c) ≤ K * δ := by
  obtain ⟨ComplexAnalyticNs18, h_le_hyp_7732, hBs⟩ := sum_le_lem_1090 (N := N) ha
  have hk : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hMr : 0 ≤ ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)).real Set.univ := measureReal_nonneg
  have hM : 0 ≤ (zmodDef_38 p).real Set.univ := measureReal_nonneg
  refine ⟨2 * n * N.card * (2 * ComplexAnalyticNs18 + N.card) * ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)).real Set.univ +
    4 * n * (N.card : ℝ) ^ 2 * (zmodDef_38 p).real Set.univ, ?_⟩
  intro δ hδ hδ1 a' c' ha' hc' _ h_step_hyp_47996
  have hK1 : 0 ≤ 2 * n * N.card * (2 * ComplexAnalyticNs18 + N.card) * ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)).real Set.univ := by positivity
  have hK2 : 0 ≤ 4 * n * (N.card : ℝ) ^ 2 * (zmodDef_38 p).real Set.univ := by positivity
  have hsub : ∀ (f g : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) v m μ, (f - g) v m μ = f v m μ - g v m μ :=
    fun _ _ _ _ _ => rfl
  have h_diff_on_diff_hyp_6 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ∑ v ∈ N, |((a' - c') v m μ : ℝ) - (a - c) v m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => card_sum_le_lem_64 fun v _ => by
      obtain ⟨h1, h2⟩ := h_step_hyp_47996 v m μ hμ
      rw [hsub, hsub]
      refine (abs_le_lem_2300 _ _ _ _).trans ?_
      rw [abs_sub_comm] at h1 h2
      linarith
  have hSd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |∑ v ∈ N, ((a' v m μ : ℝ) + c' v m μ) - ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)| ≤
      N.card * (2 * δ) := fun m μ hμ => by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (card_sum_le_lem_64 fun v _ => ?_)
    obtain ⟨h1, h2⟩ := h_step_hyp_47996 v m μ hμ
    have h_eq_hyp_8490 := abs_le.mp h1
    have h2' := abs_le.mp h2
    rw [abs_le]
    constructor <;> linarith [h_eq_hyp_8490.1, h_eq_hyp_8490.2, h2'.1, h2'.2]
  have h_eq_hyp_7670 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(sumZmodZmodDef_20 N (a' - c') m μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (abs_sum_le_of_zmod_lem_2 _ _ m m μ).trans (h_diff_on_diff_hyp_6 m μ hμ)
  have h_abs_mem_hyp_12 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(zmodZmodDef_270 N (a' - c') m μ : ℝ) - zmodZmodDef_270 N (a - c) m μ| ≤ N.card * (2 * δ) :=
    fun m μ hμ => (abs_sum_le_of_zmod_lem_4 _ _ m μ).trans (h_diff_on_diff_hyp_6 m μ hμ)
  have h_sum_mem_hyp_108 : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ∑ v ∈ N, ((a' - c') v m μ : ℝ) ≤ ComplexAnalyticNs18 + N.card := fun m μ hμ => by
    refine (integrable_sum_le_lem m μ).trans ?_
    have h : ∑ v ∈ N, (a' v m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + 1) := Finset.sum_le_sum fun v _ => by
      have := abs_le.mp (h_step_hyp_47996 v m μ hμ).1
      linarith [this.1]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    linarith [hBs m μ]
  have hF : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |((zmodZmodDef_270 N (a' - c') m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a' - c') m μ : ℝ) ^ 2) -
      ((zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ^ 2)| ≤
      2 * (N.card * (2 * δ) * (2 * ComplexAnalyticNs18 + N.card)) := fun m μ hμ => by
    have h0 := (abs_le_lem_250 hμ).le
    have h_step_hyp_38314 := (integrable_sum_le_lem (a := a) (c := c) (N := N) m μ).trans (hBs m μ)
    have e1 := abs_le_lem_1834 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_abs_mem_hyp_12 m μ hμ)
      (add_le_add ((sum_le_of_zmod_lem_42 _ m μ).trans (h_sum_mem_hyp_108 m μ hμ)) ((sum_le_of_zmod_lem_42 _ m μ).trans h_step_hyp_38314))
    have e2 := abs_le_lem_1834 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) (h_eq_hyp_7670 m μ hμ)
      (add_le_add ((sum_le_of_card_zmod_lem_2 _ m h0).trans (h_sum_mem_hyp_108 m μ hμ)) ((sum_le_of_card_zmod_lem_2 _ m h0).trans h_step_hyp_38314))
    have h_step_hyp_50370 := abs_le.mp e1
    have h_finrank_eq_hyp_16 := abs_le.mp e2
    rw [abs_le]
    constructor <;> nlinarith [h_step_hyp_50370.1, h_step_hyp_50370.2, h_finrank_eq_hyp_16.1, h_finrank_eq_hyp_16.2]
  refine ⟨?_, ?_, ?_⟩
  · unfold primeZmodDef_24
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hm : ∀ m ∈ Finset.range n,
        |(∫ μ in matrix_linear_eq_lem_80 p, ((zmodZmodDef_270 N (a' - c') m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a' - c') m μ : ℝ) ^ 2) ∂zmodDef_38 p) -
          ∫ μ in matrix_linear_eq_lem_80 p, ((zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2 - (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p| ≤
        2 * (N.card * (2 * δ) * (2 * ComplexAnalyticNs18 + N.card)) * ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)).real Set.univ := fun m _ => by
      rw [← integral_sub (integrable_eq_lem_154 ha' hc' m) (integrable_eq_lem_154 ha hc m), ← Real.norm_eq_abs]
      exact norm_integral_le_of_norm_le_const (ae_restrict_of_forall_mem measurable_abs_le_lem
        fun μ hμ => by rw [Real.norm_eq_abs]; exact hF m μ hμ)
    have hs := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    nlinarith [mul_nonneg hK2 hδ.le]
  · refine (log_le_of_prime_abs_lem (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      convex_measure_le_of_abs_lem_36 hk hδ hδ1 ?_).trans ?_
    · rw [sum_mem_lem_2036 m hμ, sum_mem_lem_2036 m hμ]
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_eq_hyp_7670 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]
  · refine (log_le_of_prime_abs_lem (C := 4 * (N.card : ℝ) ^ 2 * δ) (by positivity) fun m μ hμ =>
      convex_measure_le_of_abs_lem_36 hk hδ hδ1 ?_).trans ?_
    · rw [sum_mem_lem_960 m hμ, sum_mem_lem_960 m hμ, ← sub_div, abs_div, abs_two, div_le_iff₀ two_pos]
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      have h1 := abs_le.mp (hSd m μ hμ)
      have h2 := abs_le.mp (h_eq_hyp_7670 m μ hμ)
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    · nlinarith [mul_nonneg hK1 hδ.le]

theorem sum_integral_mem_lem_34 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    matrixMatrixDef_4 p n (sumZmodZmodDef_18 N a c) (sumZmodZmodDef_18 N a c) + matrixMatrixDef_4 p n (primeSumZmodDef_8 N a c) (primeSumZmodDef_8 N a c) + primeZmodDef_24 p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p := by
  obtain ⟨MatrixLinearNs1932, -, h_step_hyp_42998⟩ := sum_le_lem_1090 (N := N) ha
  obtain ⟨MatrixLinearNs2072, -, hBc⟩ := sum_le_lem_1090 (N := N) hc
  have hS : ∀ m μ, ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) ≤ MatrixLinearNs1932 + MatrixLinearNs2072 := fun m μ => by
    rw [Finset.sum_add_distrib]
    exact add_le_add (h_step_hyp_42998 m μ) (hBc m μ)
  have hG : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (sumZmodZmodDef_20 N (a - c) m μ : ℝ) ≤ ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) := fun m μ hμ => by
    have := NNReal.coe_le_coe.mpr (sum_le_lem_850 (N := N) (a := a) (c := c) m (abs_le_lem_250 hμ).le)
    simp only [NNReal.coe_sum, NNReal.coe_add] at this
    exact this
  have hC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (primeSumZmodDef_8 N a c m μ : ℝ) =
      ((∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) - sumZmodZmodDef_20 N (a - c) m μ) / 2 := fun m μ hμ => by
    rw [sum_mem_lem_960 m hμ, max_eq_left (sub_nonneg.mpr (hG m μ hμ))]
  have h_le_hyp_5492 : ∀ m, Measurable fun μ => ∑ v ∈ N, (a v m μ + c v m μ) := fun m =>
    Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)
  have h_le_hyp_14552 : ∀ m, Measurable (sumZmodZmodDef_18 N a c m) := fun m => by
    simp only [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    exact (((h_le_hyp_5492 m).add (measurable_eq_of_zmod_lem ha hc m)).div_const 2).indicator measurable_abs_le_lem
  have h_lt_hyp_1426 : ∀ m, Measurable (primeSumZmodDef_8 N a c m) := fun m => by
    simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    exact (((h_le_hyp_5492 m).sub (measurable_eq_of_zmod_lem ha hc m)).div_const 2).indicator measurable_abs_le_lem
  have h_step_hyp_3272 : ∀ m, IntegrableOn (fun μ => (sumZmodZmodDef_18 N a c m μ : ℝ) ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := fun m =>
    integrable_eq_lem_52 ((h_le_hyp_14552 m).coe_nnreal_real.pow_const 2) ((MatrixLinearNs1932 + MatrixLinearNs2072) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), sum_mem_lem_2036 m hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (sumZmodZmodDef_20 N (a - c) m μ)
      nlinarith
  have tensorLiouvilleDef_62 : ∀ m, IntegrableOn (fun μ => (primeSumZmodDef_8 N a c m μ : ℝ) ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) := fun m =>
    integrable_eq_lem_52 ((h_lt_hyp_1426 m).coe_nnreal_real.pow_const 2) ((MatrixLinearNs1932 + MatrixLinearNs2072) ^ 2) fun μ hμ => by
      rw [abs_of_nonneg (sq_nonneg _), hC m μ hμ]
      have := hS m μ
      have := hG m μ hμ
      have := NNReal.coe_nonneg (sumZmodZmodDef_20 N (a - c) m μ)
      nlinarith
  simp only [matrixMatrixDef_4, primeZmodDef_24, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hAC : IntegrableOn (fun μ => (sumZmodZmodDef_18 N a c m μ : ℝ) ^ 2 + (primeSumZmodDef_8 N a c m μ : ℝ) ^ 2) (matrix_linear_eq_lem_80 p) (zmodDef_38 p) :=
    (h_step_hyp_3272 m).add (tensorLiouvilleDef_62 m)
  rw [integral_exists_lem, integral_exists_lem, ← integral_const_mul, ← integral_add (h_step_hyp_3272 m) (tensorLiouvilleDef_62 m),
    ← integral_add hAC ((integrable_eq_lem_154 ha hc m).const_mul _)]
  refine setIntegral_congr_fun measurable_abs_le_lem fun μ hμ => ?_
  rw [sum_mem_lem_2036 m hμ, hC m μ hμ]
  ring

end AnalyticZeroFree.Cone.ConvexMeasureNs472
