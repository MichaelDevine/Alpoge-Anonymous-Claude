module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod194
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMemPart2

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
  {E₁ E₂ : towerBound → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

omit [Fact p.Prime] in
private theorem measurable_integral_le_lem_2 : IsFiniteMeasure (zmodDef_38 p) := by
  constructor
  unfold zmodDef_38
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]


private theorem convex_measure_le_of_measurable_card_lem (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {m : ℕ} (hm : m < n)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)}
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 U) ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L')) (zmodDef_20 S n N' U m E₁ E₂) := by
  have hb : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) := convex_measure_prop_of_measurable_lem_56 hW hU hUI (by omega)
  have he : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) := convex_measure_prop_of_measurable_lem_56 hW hU hUI hm.le
  have hint : ∀ j, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) j μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) j μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (j + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) j μ := by
    intro j μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  have hsum : ∑ j ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a j ⊓ c j))
      (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) j - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) j)) =
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 U) := by
    rw [Finset.sum_eq_single m]
    · simp [IsPrimeZmodLtPred4, ConvexMeasureNs1460.convex_measure_mem_lem_300 hUI]
    · intro j _ hj
      have h0 : IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) j - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) j = 0 := by
        simp only [IsPrimeZmodLtPred4]
        split_ifs <;> first | exact tsub_self _ | (exfalso; omega)
      rw [h0]
      simp [primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    · intro h
      exact absurd (Finset.mem_range.2 hm) h
  have hg := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hN' hE (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L')
  have hl : ∀ w ∈ N', matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 U) ≤
      tensorLiouvilleDef_126 (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
    intro w _
    have h := sum_le_of_zmod_lem_34 S ha hc hb he hint hE hF w
    rwa [hsum] at h
  have hs := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  have hc0 : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
  have hk : (N'.card : ℝ)⁻¹ * N'.card = 1 := inv_mul_cancel₀ hc0.ne'
  calc matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 U)
      = (N'.card : ℝ)⁻¹ * (N'.card * (matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 U))) := by
        rw [← mul_assoc, hk, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))
    _ ≤ _ := hg

private theorem convex_measure_prop_of_measurable_disjoint_lem_4 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card)
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (prop_fld_1338 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = matrix_linear_eq_lem_80 p) (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {v : OnePoint (ZMod p)} {L L' : towerBound → ZMod (p ^ n)}
    (hF : ConvexMeasureNs2250 E₁ E₂ v L L') :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
        (matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a q.1 ⊓ c q.1)) (artinGaloisDef_1432 (U q.2))) +
      matrixMatrixDef_4 p n (a + c) (IsSumLtPred20 n U A C) ≤
    tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L')) (zmodDef_358 S n N' U A C E₁ E₂) := by
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC h_step_hyp_16730 prop_fld_1338 hpos hUc hAC
  unfold zmodDef_358 zmodDef_332
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (abs_sum_le_lem_160 _ _ _)
    refine Finset.sum_le_sum fun q hq => ?_
    rw [convex_measure_eq_lem_5064]
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    exact mul_le_mul_of_nonneg_left (convex_measure_le_of_measurable_card_lem S hW hN' hE (h_step_hyp_16730 q.2) (hUI q.2) hm ha hc hF) (NNReal.coe_nonneg _)
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_4082]
    have h := sum_le_of_zmod_lem_34 S ha hc hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE hF ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSumLtPred20 n U A C m - IsSumLtPred20 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [primeIntegralPrimeDef, AnalyticZeroFree.core_arithmetic_prop_lem_2]
    linarith

omit [Fact p.Prime] in
private theorem cont_integrable_measurable_le_lem : ∀ᵐ μ : ℝ ∂(zmodDef_38 p), μ < (p : ℝ) := by
  unfold zmodDef_38
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with μ hμ using hμ.2

omit [Fact p.Prime] in
private theorem integrable_eq_of_measurable_lem_4 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {B B' : ℝ≥0}
    (hfB : ∀ μ, f μ ≤ B) (hgB : ∀ μ : ℝ, μ < (p : ℝ) → g μ ≤ B') : Integrable (fun μ => (f μ : ℝ) * g μ) (zmodDef_38 p) := by
  have := measurable_integral_le_lem_2 (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable (B * B') ?_
  filter_upwards [cont_integrable_measurable_le_lem (p := p)] with μ hμ
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast hfB μ) (by exact_mod_cast hgB μ hμ) (by positivity) (by positivity)

private theorem sum_mem_of_integrable_lem {κ : Type} (s : Finset κ) (F : ℝ → ℝ≥0) (w : κ → ℝ≥0) (g : κ → ℝ → ℝ≥0)
    (hi : ∀ k ∈ s, Integrable (fun μ => (F μ : ℝ) * g k μ) (zmodDef_38 p)) :
    primeIntegralPrimeDef p F (fun μ => ∑ k ∈ s, w k * g k μ) = ∑ k ∈ s, (w k : ℝ) * primeIntegralPrimeDef p F (g k) := by
  unfold primeIntegralPrimeDef
  simp only [NNReal.coe_sum, NNReal.coe_mul, Finset.mul_sum]
  rw [integral_finsetSum s fun k hk => ((hi k hk).const_mul (w k : ℝ)).congr
    (Filter.Eventually.of_forall fun μ => by dsimp only; ring)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  ring

private theorem convex_measure_eq_of_integrable_lem_12 (F g h : ℝ → ℝ≥0) (hg : Integrable (fun μ => (F μ : ℝ) * g μ) (zmodDef_38 p))
    (hh : Integrable (fun μ => (F μ : ℝ) * h μ) (zmodDef_38 p)) :
    primeIntegralPrimeDef p F (fun μ => g μ + h μ) = primeIntegralPrimeDef p F g + primeIntegralPrimeDef p F h := by
  unfold primeIntegralPrimeDef
  simp only [NNReal.coe_add, mul_add]
  exact integral_add hg hh

omit [Fact p.Prime] in
private theorem convex_measure_le_of_measurable_lem_6 {U : Set ℝ} (hU : MeasurableSet U) :
    Measurable (artinGaloisDef_1432 U) ∧ ∀ μ : ℝ, μ < (p : ℝ) → artinGaloisDef_1432 U μ ≤ (p : ℝ).toNNReal := by
  refine ⟨Measurable.indicator measurable_real_toNNReal hU, fun μ hμ => ?_⟩
  by_cases h : μ ∈ U
  · simp only [artinGaloisDef_1432, Set.indicator_of_mem h]
    exact Real.toNNReal_le_toNNReal hμ.le
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem h]

private theorem sum_mem_of_measurable_disjoint_lem (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {U : ι → Set ℝ} (h_step_hyp_16730 : ∀ i, MeasurableSet (U i)) (prop_fld_1338 : Pairwise (Function.onFun Disjoint U))
    (hpos : ∀ i, ∀ μ ∈ U i, 0 < μ) (hUc : (⋃ i, U i) = matrix_linear_eq_lem_80 p) (hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p)
    {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) :
    ∑ q ∈ Finset.range n ×ˢ Finset.univ, (matrixLinearDef_1294 n U A C q.1 q.2 : ℝ) *
        (matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2))) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a q.1 ⊓ c q.1)) (artinGaloisDef_1432 (U q.2))) +
      matrixMatrixDef_4 p n (a + c) (IsSumLtPred20 n U A C) =
    matrixMatrixDef_4 p n (a + c) C + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (sumDef_426 U (matrixLinearDef_1294 n U A C) m) := by
  classical
  set γ := matrixLinearDef_1294 n U A C with h_step_hyp_14522
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := hUc ▸ MeasurableSet.iUnion h_step_hyp_16730
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨MatrixLinearNs2072, hBc⟩ := hc.2.1
  have hφ := convex_measure_prop_of_measurable_disjoint_lem_2 hC h_step_hyp_16730 prop_fld_1338 hpos hUc hAC
  obtain ⟨h_step_hyp_23072, h_step_hyp_3432⟩ := hφ.2.1
  have convex_measure_le_lem_4042 : ∀ (f : ℝ → ℝ≥0) μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ f μ := fun f μ => Set.indicator_le_self _ _ μ
  have h_step_hyp_42830 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := fun hf => hf.indicator h_step_hyp_47430
  have hF : ∀ j, Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) j)) ∧ ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) j) μ ≤ MatrixLinearNs1932 + MatrixLinearNs2072 := fun j =>
    ⟨h_step_hyp_42830 ((ha.1 j).add (hc.1 j)), fun μ => (convex_measure_le_lem_4042 _ μ).trans (add_le_add (h_step_hyp_42998 j μ) (hBc j μ))⟩
  have hF' : ∀ m, Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) ∧ ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m) μ ≤ MatrixLinearNs1932 := fun m =>
    ⟨h_step_hyp_42830 ((ha.1 m).inf (hc.1 m)), fun μ => (convex_measure_le_lem_4042 _ μ).trans (inf_le_left.trans (h_step_hyp_42998 m μ))⟩
  have hG : ∀ (q : ℕ × ι) j, Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j)) ∧
      ∀ μ : ℝ, μ < (p : ℝ) → AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j) μ ≤ (p : ℝ).toNNReal := fun q j => by
    have h := convex_measure_le_of_measurable_lem_6 (p := p) (h_step_hyp_16730 q.2)
    refine ⟨h_step_hyp_42830 ?_, fun μ hμ => (convex_measure_le_lem_4042 _ μ).trans ?_⟩
    · simp only [IsPrimeZmodLtPred4]; split_ifs
      · exact h.1
      · exact measurable_const
    · simp only [IsPrimeZmodLtPred4]; split_ifs
      · exact h.2 μ hμ
      · exact zero_le
  have h_mem_hyp_1386 : ∀ j, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j) = fun μ =>
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j) μ +
        AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSumLtPred20 n U A C j) μ := fun j => by
    funext μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
      rw [← convex_measure_eq_of_disjoint_lem_50 prop_fld_1338 hpos hUc hAC j μ, IsMeasurableCardSumEqZeroPred, add_comm, Finset.sum_product, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hjm : j < m
      · simp [IsPrimeZmodLtPred4, hjm, sumDef_426, h_step_hyp_14522]
      · simp [IsPrimeZmodLtPred4, hjm]
    · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
  have val_fld_2826 : ∀ j, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (C j)) =
      ∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) *
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 q.1 (artinGaloisDef_1432 (U q.2)) j)) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p ((a + c) j)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsSumLtPred20 n U A C j)) := fun j => by
    rw [h_mem_hyp_1386 j, convex_measure_eq_of_integrable_lem_12, sum_mem_of_integrable_lem]
    · exact fun q _ => integrable_eq_of_measurable_lem_4 (hF j).1 (hG q j).1 (hF j).2 (hG q j).2
    · refine integrable_eq_of_measurable_lem_4 (hF j).1 (Finset.measurable_sum _ fun q _ => measurable_const.mul (hG q j).1)
        (hF j).2 (B' := ∑ q ∈ Finset.range n ×ˢ Finset.univ, γ q.1 q.2 * (p : ℝ).toNNReal) fun μ hμ => ?_
      exact Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left ((hG q j).2 μ hμ) (by positivity)
    · exact integrable_eq_of_measurable_lem_4 (hF j).1 (h_step_hyp_42830 (hφ.1 j)) (hF j).2 (B' := h_step_hyp_23072)
        fun μ _ => (convex_measure_le_lem_4042 _ μ).trans (h_step_hyp_3432 j μ)
  have val_fld_1674 : ∀ m, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (sumDef_426 U γ m) =
      ∑ i, (γ m i : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (artinGaloisDef_1432 (U i)) := fun m =>
    sum_mem_of_integrable_lem (p := p) Finset.univ (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (γ m) (fun i => artinGaloisDef_1432 (U i))
      fun i _ => integrable_eq_of_measurable_lem_4 (hF' m).1 (convex_measure_le_of_measurable_lem_6 (p := p) (h_step_hyp_16730 i)).1 (hF' m).2 (convex_measure_le_of_measurable_lem_6 (p := p) (h_step_hyp_16730 i)).2
  simp only [mul_add, Finset.sum_add_distrib, matrixMatrixDef_4, val_fld_2826, val_fld_1674, Finset.mul_sum]
  rw [Finset.sum_product (s := Finset.range n) (t := Finset.univ)
    (f := fun q : ℕ × ι => (γ q.1 q.2 : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a q.1 ⊓ c q.1)) (artinGaloisDef_1432 (U q.2)))]
  rw [Finset.sum_comm (s := Finset.range n ×ˢ Finset.univ) (t := Finset.range n)]
  ring

omit [Fact p.Prime] in
private theorem convex_measure_le_lem_3710 {κ : Type} {f : κ → ℝ → ℝ} {δ' : ℝ} (prop_fld_1140 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : IsMeasurableDisjointAbsExistsPred p δ' f U) : ∃ B : ℝ≥0, ∀ μ, artinGaloisDef_1432 (matrix_linear_eq_lem_80 p) μ ≤ B := by
  classical
  choose lo hlo hsub using hU.2.2.2.1
  refine ⟨(∑ i, (1 + δ') * lo i).toNNReal, fun μ => ?_⟩
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
    refine Real.toNNReal_le_toNNReal ((hsub i hi).2.trans ?_)
    exact Finset.single_le_sum (f := fun j => (1 + δ') * lo j)
      (fun j _ => mul_nonneg (by linarith) (hlo j).le) (Finset.mem_univ i)
  · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]

omit [Fintype J] in
private theorem convex_measure_le_lem_654 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} {U : ι → Set ℝ}
    (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ)
    {m : ℕ} (hm : m < n) {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ((A m μ - C m μ : ℝ≥0) : ℝ) - sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ δ' * μ := by
  obtain ⟨hpos, hUI, -⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
  have hμ0 : 0 < μ := hpos i μ hi
  have h_step_hyp_6358 : ∀ μ' ∈ matrix_linear_eq_lem_80 p, zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' = ((A m μ' - C m μ' : ℝ≥0) : ℝ) / μ' := by
    intro μ' hμ'
    simp only [zmodDef_194, Sum.elim_inl, Set.indicator_of_mem hμ']
    rw [NNReal.coe_sub (hAC m μ' hμ').1]
  have h_step_hyp_39804 : ∀ μ' ∈ U i, zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤
      zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ' := by
    intro μ' hμ'
    have h := abs_le.1 (hU.2.2.2.2 (Sum.inl ⟨m, hm⟩) i μ hi μ' hμ')
    linarith [h.2]
  have hw : zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ' ≤ (matrixLinearDef_1294 n U A C m i : ℝ) := by
    have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
    have h : (zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ - δ').toNNReal ≤ matrixLinearDef_1294 n U A C m i := by
      unfold matrixLinearDef_1294
      simp only [hm, ↓reduceIte]
      refine le_ciInf fun μ' => ?_
      rw [Real.toNNReal_le_iff_le_coe]
      have h_ne_zero_hyp_484 := hpos i μ' μ'.2
      rw [NNReal.coe_div, Real.coe_toNNReal _ h_ne_zero_hyp_484.le, ← h_step_hyp_6358 μ' (hUI i μ'.2)]
      exact h_step_hyp_39804 μ' μ'.2
    exact (Real.le_coe_toNNReal _).trans (by exact_mod_cast h)
  rw [convex_measure_eq_of_disjoint_lem_76 hU.2.1 _ _ hi, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have h_eq_hyp_320 : ((A m μ - C m μ : ℝ≥0) : ℝ) = zmodDef_194 p n A C ρ (Sum.inl ⟨m, hm⟩) μ * μ := by
    rw [h_step_hyp_6358 μ hμ, div_mul_cancel₀ _ hμ0.ne']
  rw [h_eq_hyp_320]
  nlinarith [mul_nonneg (sub_nonneg.2 hw) hμ0.le]

omit [Fintype J] in
private theorem norm_sum_le_of_card_lem_4 {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (prop_fld_1140 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U) (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a)
    (hc : ConvexMeasureNs1910 n c) :
    ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
      ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (sumDef_426 U (matrixLinearDef_1294 n U A C) m) +
        δ' * √(n * primeIntegralPrimeDef p (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p))) * √(matrixMatrixDef_4 p n a a) := by
  classical
  obtain ⟨hpos, hUI, -⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := hU.2.2.1 ▸ MeasurableSet.iUnion hU.1
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := convex_measure_le_lem_3710 prop_fld_1140 hU
  obtain ⟨MatrixLinearNs1932, h_step_hyp_42998⟩ := ha.2.1
  obtain ⟨core_arithmetic_mem_lem_582, hBA⟩ := hA.2.1
  have h_step_hyp_62658 : ∀ {f : ℝ → ℝ≥0}, Measurable f → Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) := fun hf => hf.indicator h_step_hyp_47430
  have h_step_hyp_48528 : ∀ {f : ℝ → ℝ≥0} {B : ℝ≥0}, (∀ μ, f μ ≤ B) → ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p f μ ≤ B :=
    fun hf μ => (Set.indicator_le_self _ _ μ).trans (hf μ)
  have hgm : Measurable (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) := measurable_real_toNNReal.indicator h_step_hyp_47430
  have h_step_hyp_15694 : ∀ f g : ℝ → ℝ≥0, 0 ≤ primeIntegralPrimeDef p f g := fun f g =>
    integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have h_lt_hyp_2040 : ∀ μ ∈ matrix_linear_eq_lem_80 p, 0 < μ := fun μ hμ => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hU.2.2.1 ▸ hμ : μ ∈ ⋃ i, U i)
    exact hpos i μ hi
  have h_step_hyp_27402 : ∀ m ∈ Finset.range n,
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) ≤
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (sumDef_426 U (matrixLinearDef_1294 n U A C) m) +
          δ' * (√(primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m))) * √(primeIntegralPrimeDef p (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)))) := by
    intro m hm'
    have hm := Finset.mem_range.1 hm'
    have h_eq_hyp_1120 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) := h_step_hyp_62658 ((ha.1 m).inf (hc.1 m))
    have h_step_hyp_11026 : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m) μ ≤ MatrixLinearNs1932 := h_step_hyp_48528 fun μ => inf_le_left.trans (h_step_hyp_42998 m μ)
    have h_measurable_hyp_28 : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) := h_step_hyp_62658 ((hA.1 m).sub (hC.1 m))
    have h_step_hyp_20296 : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ ≤ core_arithmetic_mem_lem_582 := h_step_hyp_48528 fun μ => tsub_le_self.trans (hBA m μ)
    have h_measurable_hyp_56 : Measurable (sumDef_426 U (matrixLinearDef_1294 n U A C) m) := measurable_prop_lem_38 hU.1 _ m
    have h_step_hyp_23478 : ∀ μ, sumDef_426 U (matrixLinearDef_1294 n U A C) m μ ≤ core_arithmetic_mem_lem_582 := fun μ =>
      (convex_measure_le_of_disjoint_lem_4 hU.2.1 hpos m μ).trans (tsub_le_self.trans (hBA m μ))
    have ham : Measurable (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) := h_step_hyp_62658 (ha.1 m)
    have hab : ∀ μ, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ ≤ MatrixLinearNs1932 := h_step_hyp_48528 (h_step_hyp_42998 m)
    have core_arithmetic_le_lem_4728 := integrable_eq_of_measurable_lem_4 (p := p) h_eq_hyp_1120 h_measurable_hyp_28 h_step_hyp_11026 fun μ _ => h_step_hyp_20296 μ
    have core_arithmetic_le_lem_2850 := integrable_eq_of_measurable_lem_4 (p := p) h_eq_hyp_1120 h_measurable_hyp_56 h_step_hyp_11026 fun μ _ => h_step_hyp_23478 μ
    have core_arithmetic_le_lem_3670 := integrable_eq_of_measurable_lem_4 (p := p) ham hgm hab fun μ _ => hBg μ
    have key : ∫ μ, ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m) μ : ℝ) * AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m) μ -
        AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m) μ * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) ∂zmodDef_38 p ≤
        ∫ μ, δ' * ((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) * artinGaloisDef_1432 (matrix_linear_eq_lem_80 p) μ) ∂zmodDef_38 p := by
      refine integral_mono (core_arithmetic_le_lem_4728.sub core_arithmetic_le_lem_2850) (core_arithmetic_le_lem_3670.const_mul δ') fun μ => ?_
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · have hg := convex_measure_le_lem_654 hU hAC hm hμ
        have hμ0 := h_lt_hyp_2040 μ hμ
        simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_mem hμ, Real.coe_toNNReal _ hμ0.le]
        have hFa : ((a m ⊓ c m) μ : ℝ) ≤ a m μ := by exact_mod_cast inf_le_left
        have hF0 : 0 ≤ ((a m ⊓ c m) μ : ℝ) := NNReal.coe_nonneg _
        calc ((a m ⊓ c m) μ : ℝ) * ((A m - C m) μ : ℝ≥0) - ((a m ⊓ c m) μ : ℝ) * sumDef_426 U (matrixLinearDef_1294 n U A C) m μ
            = ((a m ⊓ c m) μ : ℝ) * (((A m μ - C m μ : ℝ≥0) : ℝ) - sumDef_426 U (matrixLinearDef_1294 n U A C) m μ) := by
              rw [Pi.sub_apply]; ring
          _ ≤ ((a m ⊓ c m) μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_left hg hF0
          _ ≤ (a m μ : ℝ) * (δ' * μ) := mul_le_mul_of_nonneg_right hFa (by positivity)
          _ = δ' * ((a m μ : ℝ) * μ) := by ring
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, artinGaloisDef_1432, Set.indicator_of_notMem hμ]
    rw [integral_sub core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850, integral_const_mul] at key
    have tensorLiouvilleDef_128 : ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) * artinGaloisDef_1432 (matrix_linear_eq_lem_80 p) μ ∂zmodDef_38 p ≤
        √(primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m))) * √(primeIntegralPrimeDef p (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p))) := by
      have := measurable_integral_le_lem_2 (p := p)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ))
        (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p) μ))
        (MemLp.of_bound (μ := zmodDef_38 p) ham.coe_nnreal_real.aestronglyMeasurable MatrixLinearNs1932
          (Filter.Eventually.of_forall fun μ => by simpa using hab μ))
        (MemLp.of_bound (μ := zmodDef_38 p) hgm.coe_nnreal_real.aestronglyMeasurable CoreArithmeticNs1276
          (Filter.Eventually.of_forall fun μ => by simpa using hBg μ))
      simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h
      simpa [primeIntegralPrimeDef, _root_.sq] using h
    have artin_galois_eq_lem_4406 : primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (sumDef_426 U (matrixLinearDef_1294 n U A C) m) ≤
        δ' * ∫ μ, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m) μ : ℝ) * artinGaloisDef_1432 (matrix_linear_eq_lem_80 p) μ ∂zmodDef_38 p := key
    nlinarith [mul_le_mul_of_nonneg_left tensorLiouvilleDef_128 prop_fld_1140]
  have hsum := Finset.sum_le_sum h_step_hyp_27402
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  set G : ℕ → ℝ := fun m => primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) with h_step_hyp_17858
  have h_ne_zero_hyp_1506 : ∀ m, 0 ≤ G m := fun m => h_step_hyp_15694 _ _
  have h_step_hyp_9926 : matrixMatrixDef_4 p n a a = ∑ m ∈ Finset.range n, G m := rfl
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun m => √(G m)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Real.sq_sqrt (h_ne_zero_hyp_1506 _)] at cs
  have hs0 : 0 ≤ ∑ m ∈ Finset.range n, √(G m) := Finset.sum_nonneg fun m _ => Real.sqrt_nonneg _
  have hcs : ∑ m ∈ Finset.range n, √(G m) ≤ √(n : ℝ) * √(matrixMatrixDef_4 p n a a) := by
    rw [h_step_hyp_9926, ← Real.sqrt_mul (Nat.cast_nonneg _), mul_comm]
    calc ∑ m ∈ Finset.range n, √(G m) = √((∑ m ∈ Finset.range n, √(G m)) ^ 2) := (Real.sqrt_sq hs0).symm
      _ ≤ √((∑ m ∈ Finset.range n, G m) * n) := Real.sqrt_le_sqrt cs
  have hK0 : 0 ≤ √(primeIntegralPrimeDef p (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p))) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_right hcs hK0
  have h3 := mul_le_mul_of_nonneg_left h2 prop_fld_1140
  nlinarith

theorem convex_measure_prop_of_measurable_card_lem_14 (hW : IsConvexMeasureIffPred8) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : ConvexMeasureNs1910 n A)
    (hC : ConvexMeasureNs1910 n C) (hAC : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (core_arithmetic_eq_lem_8390 linearRecurrenceDef_38 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, ConvexMeasureNs1910 n (core_arithmetic_eq_lem_8390 j)) (h_step_hyp_17692 : ∀ j, ConvexMeasureNs1910 n (linearRecurrenceDef_38 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ matrix_linear_eq_lem_80 p, (ρ j m μ : ℝ) ≤ μ)
    (h_mem_hyp_3336 : ∀ j m, ∀ μ ∈ matrix_linear_eq_lem_80 p, C m μ < A m μ → linearRecurrenceDef_38 j m μ + ρ j m μ ≤ core_arithmetic_eq_lem_8390 j m μ)
    (h_mem_hyp_3848 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, ρ j m μ ≤ t ∧ t ≤ core_arithmetic_eq_lem_8390 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, linearRecurrenceDef_38 j m μ ≤ core_arithmetic_eq_lem_8390 j m μ ∧ core_arithmetic_eq_lem_8390 j (m + 1) μ ≤ linearRecurrenceDef_38 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), IsMeasurableDisjointAbsExistsPred p δ' (zmodDef_194 p n A C ρ) U →
      ∀ (a c : ℕ → ℝ → ℝ≥0), ConvexMeasureNs1910 n a → ConvexMeasureNs1910 n c → ∀ (v : OnePoint (ZMod p)) (L L' : towerBound → ZMod (p ^ n)),
        ConvexMeasureNs2250 E₁ E₂ v L L' →
        matrixMatrixDef_4 p n (a + c) C + ∑ m ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m ⊓ c m)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (A m - C m)) -
            δ * (√(matrixMatrixDef_4 p n a a) + √(matrixMatrixDef_4 p n c c)) ≤
          tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L')) (zmodDef_358 S n N' U A C E₁ E₂) := by
  classical
  set s : ℝ := √(n * primeIntegralPrimeDef p (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p)) (artinGaloisDef_1432 (matrix_linear_eq_lem_80 p))) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  refine ⟨δ / (s + 1), by positivity, fun δ' val_fld_4130 h_le_hyp_11244 ι _ U hU a c ha hc v L L' hF => ?_⟩
  obtain ⟨hpos, hUI, -⟩ := convex_measure_eq_zero_lem_88 (A := A) (C := C) (n := n) hU
  have h1 := convex_measure_prop_of_measurable_disjoint_lem_4 S hW hN' hE hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc hF
  have h2 := sum_mem_of_measurable_disjoint_lem (p := p) hA hC hAC hU.1 hU.2.1 hpos hU.2.2.1 hUI ha hc
  have h3 := norm_sum_le_of_card_lem_4 val_fld_4130.le hU hA hC hAC ha hc
  have h4 : δ' * s ≤ δ := by
    calc δ' * s ≤ δ / (s + 1) * s := mul_le_mul_of_nonneg_right h_le_hyp_11244 hs0
      _ = δ * (s / (s + 1)) := by ring
      _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) hδ.le
      _ = δ := mul_one δ
  rw [← hs] at h3
  nlinarith [mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (matrixMatrixDef_4 p n a a)),
    mul_nonneg hδ.le (Real.sqrt_nonneg (matrixMatrixDef_4 p n c c))]

end AnalyticZeroFree.Cone.ConvexMeasureNs794
