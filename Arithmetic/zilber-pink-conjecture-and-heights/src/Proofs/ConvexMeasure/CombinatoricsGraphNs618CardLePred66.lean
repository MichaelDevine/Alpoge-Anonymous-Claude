module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod324
public import Proofs.CoreArithmetic.ConvexMeasureNs60SumZmodZmod
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableAbsLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618AbsLe250

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ConvexMeasureNs1652

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {N : Finset (OnePoint (ZMod p))} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}

def IsCardLePred66 (k : ℕ) (a c : ℕ → ℝ → ℝ≥0) : ℕ → ℝ → ℝ≥0 :=
  fun m μ => if a m μ = c m μ then 0 else μ.toNNReal / k

private theorem coeff_exists_lem_68 {a₀ c₀ : ℕ → ℝ → ℝ≥0} (hk : 3 ≤ N.card) (m : ℕ) {μ : ℝ} (h0 : 0 < μ)
    (hcle : c₀ m μ ≤ a₀ m μ)
    (hd : a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    c₀ m μ + IsCardLePred66 N.card a₀ c₀ m μ + IsCardLePred66 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (IsCardLePred66 N.card a₀ c₀ m μ : ℝ) ≤ μ := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ N.card := by exact_mod_cast (show 1 ≤ N.card by omega)
  unfold IsCardLePred66
  split_ifs with he
  · simp only [add_zero, NNReal.coe_zero]; exact ⟨hcle, h0.le⟩
  · obtain ⟨core_arithmetic_eq_lem_3242, -⟩ := hd.resolve_left he
    have h_coeff_eq_hyp_48 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
      rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe]; push_cast; rw [Real.coe_toNNReal _ h0.le]
      have : μ / N.card + μ / N.card = 2 * μ / N.card := by ring
      linarith
    · rw [h_coeff_eq_hyp_48]; exact div_le_self h0.le schemes_curves_mem_lem_272

theorem convex_measure_prop_lem_1662 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : ConvexMeasureNs1910 n (sumZmodZmodDef_18 N a c) := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose MatrixLinearNs1932 h_step_hyp_42998 using fun v => (ha v).2.1
  choose MatrixLinearNs2072 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * MatrixLinearNs1932 v + MatrixLinearNs2072 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).add
      (measurable_eq_of_zmod_lem ha hc m)).div_const 2) h_step_hyp_47430
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      have hg := sum_le_of_card_zmod_lem_2 (N := N) (a - c) m (abs_le_lem_250 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ MatrixLinearNs1932 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_step_hyp_42998 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have det_eq_lem_132 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ MatrixLinearNs1932 v + MatrixLinearNs2072 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_step_hyp_42998 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_le_hyp_13608 := Finset.sum_le_sum det_eq_lem_132
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ MatrixLinearNs1932 v := fun v _ => NNReal.coe_nonneg _
      have h_le_hyp_1842 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      have matrix_linear_eq_lem_9940 : ∑ v ∈ N, (2 * (MatrixLinearNs1932 v : ℝ) + MatrixLinearNs2072 v) = 2 * ∑ v ∈ N, (MatrixLinearNs1932 v : ℝ) + ∑ v ∈ N, (MatrixLinearNs2072 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have matrix_linear_eq_lem_662 : ∑ v ∈ N, ((MatrixLinearNs1932 v : ℝ) + MatrixLinearNs2072 v) = ∑ v ∈ N, (MatrixLinearNs1932 v : ℝ) + ∑ v ∈ N, (MatrixLinearNs2072 v : ℝ) :=
        Finset.sum_add_distrib
      have h_le_hyp_10968 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (MatrixLinearNs2072 v)
      linarith
    · simp [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_step_hyp_35236 := abs_sum_le_lem_128 (N := N) ha hc m μ
      have h1 := le_abs_self ((sumZmodZmodDef_20 N (a - c) (m + 1) μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ)
      have h2 := neg_abs_le ((sumZmodZmodDef_20 N (a - c) (m + 1) μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      push_cast
      linarith
    · simp [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · obtain ⟨hg, hz⟩ := convex_measure_eq_zero_lem_652 (N := N) ha hc hm hμ
      simp [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, hg, hz]
    · simp [sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem convex_measure_prop_lem_330 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) : ConvexMeasureNs1910 n (primeSumZmodDef_8 N a c) := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  choose MatrixLinearNs1932 h_step_hyp_42998 using fun v => (ha v).2.1
  choose MatrixLinearNs2072 hBc using fun v => (hc v).2.1
  refine ⟨fun m => ?_, ⟨∑ v ∈ N, (2 * MatrixLinearNs1932 v + MatrixLinearNs2072 v), fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · exact Measurable.indicator (((Finset.measurable_sum N fun v _ => ((ha v).1 m).add ((hc v).1 m)).sub
      (measurable_eq_of_zmod_lem ha hc m)).div_const 2) h_step_hyp_47430
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      have hg := sum_le_of_card_zmod_lem_2 (N := N) (a - c) m (abs_le_lem_250 hμ).le
      have hd : ∀ v ∈ N, ((a - c) v m μ : ℝ) ≤ MatrixLinearNs1932 v := fun v _ =>
        (NNReal.coe_le_coe.mpr (tsub_le_self.trans (h_step_hyp_42998 v m μ)))
      have hs1 := Finset.sum_le_sum hd
      have det_eq_lem_132 : ∀ v ∈ N, (a v m μ : ℝ) + c v m μ ≤ MatrixLinearNs1932 v + MatrixLinearNs2072 v := fun v _ =>
        add_le_add (NNReal.coe_le_coe.mpr (h_step_hyp_42998 v m μ)) (NNReal.coe_le_coe.mpr (hBc v m μ))
      have h_le_hyp_13608 := Finset.sum_le_sum det_eq_lem_132
      have hB : ∀ v ∈ N, (0 : ℝ) ≤ MatrixLinearNs1932 v := fun v _ => NNReal.coe_nonneg _
      have h_le_hyp_1842 := Finset.sum_nonneg hB
      rw [← NNReal.coe_le_coe]
      push_cast
      rw [NNReal.coe_sub_def]
      push_cast
      have matrix_linear_eq_lem_9940 : ∑ v ∈ N, (2 * (MatrixLinearNs1932 v : ℝ) + MatrixLinearNs2072 v) = 2 * ∑ v ∈ N, (MatrixLinearNs1932 v : ℝ) + ∑ v ∈ N, (MatrixLinearNs2072 v : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      have matrix_linear_eq_lem_662 : ∑ v ∈ N, ((MatrixLinearNs1932 v : ℝ) + MatrixLinearNs2072 v) = ∑ v ∈ N, (MatrixLinearNs1932 v : ℝ) + ∑ v ∈ N, (MatrixLinearNs2072 v : ℝ) :=
        Finset.sum_add_distrib
      have h_le_hyp_10968 := Finset.sum_nonneg fun v (_ : v ∈ N) => NNReal.coe_nonneg (MatrixLinearNs2072 v)
      have hS := Finset.sum_nonneg fun v (_ : v ∈ N) => add_nonneg (NNReal.coe_nonneg (a v m μ)) (NNReal.coe_nonneg (c v m μ))
      have hmax : max (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) - sumZmodZmodDef_20 N (a - c) m μ) 0 ≤
          ∑ v ∈ N, ((a v m μ : ℝ) + c v m μ) :=
        max_le (by linarith [NNReal.coe_nonneg (sumZmodZmodDef_20 N (a - c) m μ)]) hS
      linarith
    · simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      refine div_le_div_of_nonneg_right ?_ (by norm_num)
      have h_step_hyp_35236 := abs_sum_le_lem_128 (N := N) ha hc m μ
      have h1 := le_abs_self ((sumZmodZmodDef_20 N (a - c) (m + 1) μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ)
      have h2 := neg_abs_le ((sumZmodZmodDef_20 N (a - c) (m + 1) μ : ℝ) - sumZmodZmodDef_20 N (a - c) m μ)
      rw [← NNReal.coe_le_coe]
      rw [NNReal.coe_sub_def, NNReal.coe_sub_def]
      push_cast
      exact max_le_max (by linarith) le_rfl
    · simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · obtain ⟨hg, hz⟩ := convex_measure_eq_zero_lem_652 (N := N) ha hc hm hμ
      simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ, hg, hz]
    · simp [primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]

theorem convex_measure_le_lem_2874 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, primeSumZmodDef_8 N a c m μ ≤ sumZmodZmodDef_18 N a c m μ ∧ sumZmodZmodDef_18 N a c (m + 1) μ ≤ primeSumZmodDef_8 N a c m μ := by
  intro m μ hμ
  have hμ0 := (abs_le_lem_250 hμ).le
  have key : ∀ v ∈ N, ((a v (m + 1) μ : ℝ) + c v (m + 1) μ) + ((a - c) v (m + 1) μ : ℝ) +
      ((a - c) v m μ : ℝ) ≤ (a v m μ : ℝ) + c v m μ := by
    intro v _
    obtain ⟨h1, h2⟩ := hac v m μ hμ
    obtain ⟨h3, -⟩ := hac v (m + 1) μ hμ
    simp only [Pi.sub_apply, NNReal.coe_sub h1, NNReal.coe_sub h3]
    have : (a v (m + 1) μ : ℝ) ≤ c v m μ := by exact_mod_cast h2
    linarith
  have g1 := sum_le_of_card_zmod_lem_2 (N := N) (a - c) m hμ0
  have g2 := sum_le_of_card_zmod_lem_2 (N := N) (a - c) (m + 1) hμ0
  have hsum := Finset.sum_le_sum key
  simp only [Finset.sum_add_distrib] at hsum
  simp only [sumZmodZmodDef_18, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  constructor
  · exact div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  · refine div_le_div_of_nonneg_right ?_ (by norm_num)
    apply le_tsub_of_add_le_right
    rw [← NNReal.coe_le_coe]
    push_cast
    simp only [Finset.sum_add_distrib]
    linarith

theorem sum_mem_lem_646 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, sumZmodZmodDef_18 N a c m μ + primeSumZmodDef_8 N a c m μ = ∑ v ∈ N, (a v m μ + c v m μ) := by
  intro m μ hμ
  have hg := sum_le_lem_850 (N := N) (a := a) (c := c) m (abs_le_lem_250 hμ).le
  simp only [sumZmodZmodDef_18, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  rw [← add_div, add_assoc, add_tsub_cancel_of_le hg, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]

theorem convex_measure_mem_lem_330 (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, sumZmodZmodDef_18 N a c m μ - primeSumZmodDef_8 N a c m μ = sumZmodZmodDef_20 N (a - c) m μ := by
  intro m μ hμ
  have hg := sum_le_lem_850 (N := N) (a := a) (c := c) m (abs_le_lem_250 hμ).le
  simp only [sumZmodZmodDef_18, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
  have hle : (∑ v ∈ N, (a v m μ + c v m μ) - sumZmodZmodDef_20 N (a - c) m μ) / 2 ≤
      (∑ v ∈ N, (a v m μ + c v m μ) + sumZmodZmodDef_20 N (a - c) m μ) / 2 :=
    div_le_div_of_nonneg_right (tsub_le_self.trans le_self_add) (by norm_num)
  rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hg]
  push_cast; ring

theorem convex_measure_le_of_zmod_lem_80 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    sumZmodZmodDef_20 N d m μ ≤ zmodZmodDef_270 N d m μ := by
  have h0 := abs_le_lem_250 hμ
  rw [← NNReal.coe_le_coe, convex_measure_eq_of_zmod_lem_276 d m h0, zmodZmodDef_270, NNReal.coe_mul, Real.coe_toNNReal _ h0.le]
  exact mul_le_mul_of_nonneg_left (AnalyticZeroFree.ConvexMeasureNs60.sum_ne_lem_14 N _) h0.le

theorem abs_sum_le_of_zmod_lem (d d' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) (μ : ℝ) :
    |(sumZmodZmodDef_20 N d m μ : ℝ) - sumZmodZmodDef_20 N d' m μ| ≤ ∑ v ∈ N, |(d v m μ : ℝ) - d' v m μ| := by
  rw [sumZmodZmodDef_20, sumZmodZmodDef_20, Real.coe_toNNReal', Real.coe_toNNReal']
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) - 2 * μ) -
      (∑ v ∈ N, (2 * min (d' v m μ : ℝ) μ - d' v m μ) - 2 * μ) =
      ∑ v ∈ N, ((2 * min (d v m μ : ℝ) μ - d v m μ) - (2 * min (d' v m μ : ℝ) μ - d' v m μ)) by
    simp only [Finset.sum_sub_distrib]; ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => abs_le_lem_2228 _ _ _)

theorem abs_zmod_le_lem_16 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    ∃ K : ℝ, ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0, (∀ v, ConvexMeasureNs1910 n (a' v)) →
      (∀ v, ConvexMeasureNs1910 n (c' v)) → (∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c' v i μ ≤ a' v i μ ∧ a' v (i + 1) μ ≤ c' v i μ) →
      (∀ v m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a v m μ : ℝ) - a' v m μ| ≤ δ ∧ |(c v m μ : ℝ) - c' v m μ| ≤ δ) →
      |primeZmodDef_24 p n N a' c' - primeZmodDef_24 p n N a c| ≤ K * δ ∧
        finrankSubmoduleLogDef p n (sumZmodZmodDef_18 N a' c') (sumZmodZmodDef_18 N a c) ≤ K * δ ∧ finrankSubmoduleLogDef p n (primeSumZmodDef_8 N a' c') (primeSumZmodDef_8 N a c) ≤ K * δ := by
  exact ConvexMeasureNs472.abs_zmod_le_lem_16 hW ha hc hac

theorem sum_integral_mem_lem_34 (hW : IsConvexMeasureIffPred8) (ha : ∀ v, ConvexMeasureNs1910 n (a v)) (hc : ∀ v, ConvexMeasureNs1910 n (c v))
    (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ) :
    matrixMatrixDef_4 p n (sumZmodZmodDef_18 N a c) (sumZmodZmodDef_18 N a c) + matrixMatrixDef_4 p n (primeSumZmodDef_8 N a c) (primeSumZmodDef_8 N a c) + primeZmodDef_24 p n N a c =
      ∑ m ∈ Finset.range n, ∫ μ in matrix_linear_eq_lem_80 p, ((1 / 2) * (∑ v ∈ N, ((a v m μ : ℝ) + c v m μ)) ^ 2 +
        (1 / 2) * (zmodZmodDef_270 N (a - c) m μ : ℝ) ^ 2) ∂zmodDef_38 p := by
  exact ConvexMeasureNs472.sum_integral_mem_lem_34 hW ha hc hac

theorem card_eq_zero_lem_56 (hW : IsConvexMeasureIffPred8) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a₀) (hc : ConvexMeasureNs1910 n c₀)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    primeZmodDef_24 p n N (fun _ => a₀) (fun _ => c₀) = 0 ∧
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, sumZmodZmodDef_18 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (a₀ m μ - IsCardLePred66 N.card a₀ c₀ m μ) ∧
        primeSumZmodDef_8 N (fun _ => a₀) (fun _ => c₀) m μ = N.card * (c₀ m μ + IsCardLePred66 N.card a₀ c₀ m μ) := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  refine ⟨?_, fun m μ hμ => ?_⟩
  · rw [primeZmodDef_24]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun m _ => setIntegral_eq_zero_of_forall_eq_zero fun μ hμ => ?_)
    obtain ⟨h1, h2⟩ := card_eq_lem_404 (N := N) hk m (abs_le_lem_250 hμ) (hac m μ hμ).1 (hd m μ hμ)
    rw [h1, h2, sub_self]
  · have h0 := abs_le_lem_250 hμ
    obtain ⟨h1, -⟩ := card_eq_lem_404 (N := N) hk m h0 (hac m μ hμ).1 (hd m μ hμ)
    have hcle : (c₀ m μ : ℝ) ≤ a₀ m μ := by exact_mod_cast (hac m μ hμ).1
    simp only [sumZmodZmodDef_18, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, IsCardLePred66]
    split_ifs at h1 ⊢ with he
    · have hg : sumZmodZmodDef_20 N ((fun _ => a₀) - fun _ => c₀) m μ = 0 := by exact_mod_cast h1
      rw [hg, he]
      simp only [Finset.sum_const, nsmul_eq_mul, add_zero, tsub_zero]
      constructor <;> (rw [← NNReal.coe_inj]; push_cast; ring)
    · obtain ⟨core_arithmetic_eq_lem_3242, has_deriv_eq_lem_62⟩ := (hd m μ hμ).resolve_left he
      have abs_exists_lem_270 : 2 * μ ≤ N.card * ((a₀ m μ : ℝ) - c₀ m μ) := by
        have := (div_le_iff₀ core_arithmetic_exists_lem_758).mp core_arithmetic_eq_lem_3242; linarith
      have h_coeff_eq_hyp_48 : ((μ.toNNReal / N.card : ℝ≥0) : ℝ) = μ / N.card := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h0.le, NNReal.coe_natCast]
      have hle : μ.toNNReal / N.card ≤ a₀ m μ := by
        rw [← NNReal.coe_le_coe, h_coeff_eq_hyp_48, div_le_iff₀ core_arithmetic_exists_lem_758]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      have hg : sumZmodZmodDef_20 N ((fun _ => a₀) - fun _ => c₀) m μ ≤ ∑ v ∈ N, (a₀ m μ + c₀ m μ) := by
        rw [← NNReal.coe_le_coe, h1]; push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        nlinarith [NNReal.coe_nonneg (c₀ m μ)]
      constructor
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_add, h1, NNReal.coe_mul, NNReal.coe_sub hle, h_coeff_eq_hyp_48]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring
      · rw [← NNReal.coe_inj, NNReal.coe_div, NNReal.coe_sub hg, h1, NNReal.coe_mul, NNReal.coe_add, h_coeff_eq_hyp_48]
        push_cast
        simp only [Finset.sum_const, nsmul_eq_mul]
        field_simp
        ring

theorem card_mem_lem_24 (hW : IsConvexMeasureIffPred8) {a₀ c₀ : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a₀) (hc : ConvexMeasureNs1910 n c₀)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c₀ i μ ≤ a₀ i μ ∧ a₀ (i + 1) μ ≤ c₀ i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, a₀ m μ = c₀ m μ ∨ (2 * μ / N.card ≤ (a₀ m μ : ℝ) - c₀ m μ ∧ (a₀ m μ : ℝ) - c₀ m μ ≤ μ)) :
    ConvexMeasureNs1910 n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₀ m - IsCardLePred66 N.card a₀ c₀ m)) ∧
      ConvexMeasureNs1910 n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c₀ m + IsCardLePred66 N.card a₀ c₀ m)) ∧
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c₀ m + IsCardLePred66 N.card a₀ c₀ m) μ ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₀ m - IsCardLePred66 N.card a₀ c₀ m) μ ∧
        AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a₀ (m + 1) - IsCardLePred66 N.card a₀ c₀ (m + 1)) μ ≤ AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c₀ m + IsCardLePred66 N.card a₀ c₀ m) μ := by
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ m, Measurable (IsCardLePred66 N.card a₀ c₀ m) := by
    intro m
    have hE : MeasurableSet {x | a₀ m x = c₀ m x} := by
      have : {x | a₀ m x = c₀ m x} = {x | a₀ m x ≤ c₀ m x} ∩ {x | c₀ m x ≤ a₀ m x} := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_setOf_eq]; exact le_antisymm_iff
      rw [this]
      exact (measurableSet_le (ha.1 m) (hc.1 m)).inter (measurableSet_le (hc.1 m) (ha.1 m))
    exact Measurable.ite hE measurable_const (measurable_real_toNNReal.div_const _)
  have facts : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, c₀ m μ + IsCardLePred66 N.card a₀ c₀ m μ + IsCardLePred66 N.card a₀ c₀ m μ ≤ a₀ m μ ∧
      (IsCardLePred66 N.card a₀ c₀ m μ : ℝ) ≤ μ := fun m μ hμ =>
    coeff_exists_lem_68 (N := N) hk m (abs_le_lem_250 hμ) (hac m μ hμ).1 (hd m μ hμ)
  have hsa : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsCardLePred66 N.card a₀ c₀ m μ ≤ a₀ m μ := fun m μ hμ =>
    le_trans (by simp only [add_assoc]; exact le_add_self.trans (add_le_add_right le_add_self _)) (facts m μ hμ).1
  have h_step_hyp_50286 : ∀ m μ, IsCardLePred66 N.card a₀ c₀ (m + 1) μ = 0 ∨
      IsCardLePred66 N.card a₀ c₀ (m + 1) μ = μ.toNNReal / N.card := by
    intro m μ; unfold IsCardLePred66; split_ifs <;> simp
  have h_iff_hyp_34 : ∀ m μ, IsCardLePred66 N.card a₀ c₀ m μ = 0 ∨ IsCardLePred66 N.card a₀ c₀ m μ = μ.toNNReal / N.card := by
    intro m μ; unfold IsCardLePred66; split_ifs <;> simp
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  refine ⟨⟨fun m => ((ha.1 m).sub (polynomial_rings_eq_of_mvpoly_poly_lem_560 m)).indicator h_step_hyp_47430, ⟨MatrixLinearNs1932, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    ⟨fun m => ((hc.1 m).add (polynomial_rings_eq_of_mvpoly_poly_lem_560 m)).indicator h_step_hyp_47430, ⟨MatrixLinearNs2072 + p, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩,
    fun m μ hμ => ?_⟩
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]; exact tsub_le_self.trans (h_step_hyp_42998 m μ)
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have h1 := hsa m μ hμ
      have h2 := hsa (m + 1) μ hμ
      have hf := (facts m μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := ha.2.2.1 m μ
      rw [← NNReal.coe_le_coe, NNReal.coe_sub h1, NNReal.coe_sub h2]
      rw [← NNReal.coe_le_coe] at hf hi hst
      push_cast at hf hi hst
      rcases h_step_hyp_50286 m μ with hs | hs <;> rcases h_iff_hyp_34 m μ with hs' | hs' <;> rw [hs] <;> rw [hs'] at hf ⊢ <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, IsCardLePred66, h1, h2]
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hs := (facts m μ hμ).2
      have hp : μ < p := by have := hμ; rw [hW.1 p] at this; exact this.2
      rw [← NNReal.coe_le_coe]; push_cast
      have := NNReal.coe_le_coe.mpr (hBc m μ)
      linarith
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
      have hf := (facts (m + 1) μ hμ).1
      have hi := (hac m μ hμ).2
      have hst := hc.2.2.1 m μ
      rw [← NNReal.coe_le_coe] at hf hi hst ⊢
      push_cast at hf hi hst ⊢
      rcases h_step_hyp_50286 m μ with hs | hs <;> rcases h_iff_hyp_34 m μ with hs' | hs' <;> rw [hs] at hf ⊢ <;> rw [hs'] <;>
        push_cast at hf ⊢ <;> linarith [NNReal.coe_nonneg (μ.toNNReal / N.card), NNReal.coe_nonneg (c₀ m μ)]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  · funext μ
    have h1 := congrFun (ha.2.2.2 m hm) μ
    have h2 := congrFun (hc.2.2.2 m hm) μ
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, IsCardLePred66, h1, h2]
  · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ, Pi.sub_apply, Pi.add_apply]
    have h1 := hsa m μ hμ
    have h2 := hsa (m + 1) μ hμ
    have hf := (facts m μ hμ).1
    have hi := (hac m μ hμ).2
    refine ⟨le_tsub_of_add_le_right hf, ?_⟩
    exact tsub_le_self.trans (hi.trans le_self_add)

end AnalyticZeroFree.Cone
