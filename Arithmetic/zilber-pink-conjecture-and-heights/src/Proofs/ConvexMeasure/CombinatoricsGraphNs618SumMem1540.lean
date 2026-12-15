module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Zmod332
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurablePrimeLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLt38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe618
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe42
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableLe24
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLeZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

variable {ι : Type} [Fintype ι]


private theorem sum_mem_lem_1540 (f g : ℕ → ℝ → ℝ≥0) : matrixMatrixDef_4 p n f g = matrixMatrixDef_4 p n g f := by
  unfold matrixMatrixDef_4
  exact Finset.sum_congr rfl fun i _ => ConvexMeasureNs1982.measurable_le_lem_42 _ _

private theorem sum_mem_lem_1220 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℕ → ℝ → ℝ≥0)
    {δ F g : ℕ → ℝ → ℝ≥0} (hδ : ConvexMeasureNs1910 n δ) (hf : ∀ q ∈ t, ConvexMeasureNs1910 n (f q)) (hg : ConvexMeasureNs1910 n g)
    (hF : ∀ i, AnalyticZeroFree.core_arithmetic_prop_lem_2 p (F i) = ∑ q ∈ t, w q • AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f q i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) :
    matrixMatrixDef_4 p n δ F = ∑ q ∈ t, (w q : ℝ) * matrixMatrixDef_4 p n δ (f q) + matrixMatrixDef_4 p n δ g := by
  have hi : ∀ i, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (δ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (F i)) =
      ∑ q ∈ t, (w q : ℝ) * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (δ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (f q i)) +
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (δ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (g i)) := by
    intro i
    rw [hF i, convex_measure_eq_lem_2398 (ConvexMeasureNs1982.sum_mem_lem_248 t _ fun q hq => (ConvexMeasureNs1286.convex_measure_eq_lem_7328 (hf q hq) i).smul (w q))
      (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hg i) (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hδ i),
      ConvexMeasureNs1982.sum_mem_lem_1880 t w _ (fun q hq => ConvexMeasureNs1286.convex_measure_eq_lem_7328 (hf q hq) i)
        (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hδ i)]
  unfold matrixMatrixDef_4
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_add_distrib]
  congr 1
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_mem_of_zmod_lem_18 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (H : ConvexMeasureNs1982.ZmodStruct54 N n a c U ω) {φ : ℕ → ℝ → ℝ≥0}
    (hφ : ConvexMeasureNs1910 n φ) (hA : ConvexMeasureNs1910 n (sumZmodZmodDef_18 N a c)) (hC : ConvexMeasureNs1910 n (primeSumZmodDef_8 N a c)) :
    matrixMatrixDef_4 p n (sumZmodZmodDef_18 N a c) φ + matrixMatrixDef_4 p n (primeSumZmodDef_8 N a c) φ = ∑ w ∈ N, (matrixMatrixDef_4 p n (a w) φ + matrixMatrixDef_4 p n (c w) φ) := by
  have hi : ∀ i, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (sumZmodZmodDef_18 N a c i)) +
      primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeSumZmodDef_8 N a c i)) =
        ∑ w ∈ N, (primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a w i)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (φ i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c w i))) := by
    intro i
    have e1 : ∑ w ∈ N, (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a w i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c w i)) =
        ∑ w ∈ N, (1 : ℝ≥0) • (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a w i) + AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c w i)) := by simp
    rw [← convex_measure_eq_lem_2398 (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hA i) (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hC i) (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hφ i),
      ConvexMeasureNs1982.sum_mem_lem_542 H i, e1,
      ConvexMeasureNs1982.sum_mem_lem_1880 N _ _ (fun w _ => (ConvexMeasureNs1286.convex_measure_eq_lem_7328 (H.ha w) i).add
        (ConvexMeasureNs1286.convex_measure_eq_lem_7328 (H.hc w) i)) (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hφ i)]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [NNReal.coe_one, one_mul, convex_measure_eq_lem_2398 (ConvexMeasureNs1286.convex_measure_eq_lem_7328 (H.ha w) i) (ConvexMeasureNs1286.convex_measure_eq_lem_7328 (H.hc w) i)
      (ConvexMeasureNs1286.convex_measure_eq_lem_7328 hφ i)]
  have rhs : ∑ w ∈ N, (matrixMatrixDef_4 p n (a w) φ + matrixMatrixDef_4 p n (c w) φ) = ∑ w ∈ N, (matrixMatrixDef_4 p n φ (a w) + matrixMatrixDef_4 p n φ (c w)) :=
    Finset.sum_congr rfl fun w _ => by rw [sum_mem_lem_1540 (a w), sum_mem_lem_1540 (c w)]
  rw [rhs, sum_mem_lem_1540 (sumZmodZmodDef_18 N a c), sum_mem_lem_1540 (primeSumZmodDef_8 N a c)]
  unfold matrixMatrixDef_4
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ => hi i, Finset.sum_comm]
  exact Finset.sum_congr rfl fun w _ => Finset.sum_add_distrib

theorem convex_measure_prop_of_measurable_disjoint_lem (hW : IsConvexMeasureIffPred8) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {U : ι → Set ℝ} (h_step_hyp_16730 : ∀ i, MeasurableSet (U i))
    (prop_fld_1338 : Pairwise (Function.onFun Disjoint U)) (hUc : ⋃ i, U i = matrix_linear_eq_lem_80 p)
    (hconst : ∀ v ∈ N, ∀ m i, ∃ ω : ℝ≥0, ∀ μ ∈ U i, a v m μ - c v m μ = ω * μ.toNNReal)
    {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) :
    ∃ (γ : ℕ → ι → ℝ≥0) (φ : ℕ → ℝ → ℝ≥0), (∀ m, n ≤ m → γ m = 0) ∧ ConvexMeasureNs1910 n φ ∧
      (∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, (1 - 2 * (N.card : ℝ≥0)⁻¹) * sumDef_426 U γ m μ = sumZmodZmodDef_20 N (a - c) m μ ∧
        IsMeasurableCardSumEqZeroPred n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ = primeSumZmodDef_8 N a c m μ) ∧
      (zmodDef_332 S n N U γ φ E₁ E₂ ⊞₂ zmodDef_324 N y).ConvexMeasureNs310 ∧
      (∀ s : OnePoint (ZMod p), (zmodDef_332 S n N U γ φ E₁ E₂ ⊞₂ zmodDef_324 N y).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
        zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ∧
      ∀ s : OnePoint (ZMod p), norm_integral_eq_of_measurable_lem (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ^ 2 ≤
        (∑ q ∈ Finset.range n ×ˢ Finset.univ, (γ q.1 q.2 : ℝ) * ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_20 S n N (U q.2) q.1 E₁ E₂)) +
          ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) +
          ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N y) := by
  classical
  obtain ⟨ω, hω⟩ : ∃ ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0,
      ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal := by
    refine ⟨fun v m i => if h : v ∈ N then Classical.choose (hconst v h m i) else 0, ?_⟩
    intro v core_arithmetic_eq_lem_15176 m i μ hμ
    simp only [core_arithmetic_eq_lem_15176, ↓reduceDIte]
    exact Classical.choose_spec (hconst v core_arithmetic_eq_lem_15176 m i) μ hμ
  have H : ConvexMeasureNs1982.ZmodStruct54 N n a c U ω := ⟨hW, ha, hc, hac, hk, prop_fld_1338, hUc, hω⟩
  set γ := ConvexMeasureNs1982.IsCardZmodZmodLtPred N n ω with h_step_hyp_14522
  set φ := ConvexMeasureNs1982.zmodDef_288 N n a c U γ with h_step_hyp_7710
  have hγ : ∀ m, n ≤ m → γ m = 0 := by
    intro m hm
    funext i
    simp [h_step_hyp_14522, ConvexMeasureNs1982.IsCardZmodZmodLtPred, not_lt.2 hm]
  have hφ : ConvexMeasureNs1910 n φ := ConvexMeasureNs1982.convex_measure_prop_of_measurable_lem_92 H h_step_hyp_16730
  have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => hUc ▸ Set.subset_iUnion U i
  obtain ⟨hsfin, -, h_step_hyp_1748, -⟩ := zmod_prop_of_measurable_disjoint_lem S hW hk hE h_step_hyp_16730 prop_fld_1338 hUI γ hγ hφ
  have hA := convex_measure_prop_lem_1662 (N := N) hW ha hc hac
  have hC := convex_measure_prop_lem_330 (N := N) hW ha hc hac
  have hCA : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, primeSumZmodDef_8 N a c i μ ≤ sumZmodZmodDef_18 N a c i μ := fun i μ hμ =>
    (convex_measure_le_lem_2874 (N := N) hW ha hc hac i μ hμ).1
  have prop_fld_734 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  have h_mvpoly_poly_eq_hyp_2 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have h_matrix_eq_hyp_6 : (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
    rw [le_tsub_iff_right prop_fld_734, ← NNReal.coe_le_coe]
    push_cast
    have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) h_mvpoly_poly_eq_hyp_2
    linarith
  have h_le_hyp_11174 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hoff : ∀ m μ, μ ∉ matrix_linear_eq_lem_80 p → sumDef_426 U γ m μ = 0 := by
    intro m μ hμ
    unfold sumDef_426
    refine Finset.sum_eq_zero fun i _ => ?_
    have h := congrFun (ConvexMeasureNs1702.convex_measure_mem_lem_300 (hUI i)) μ
    rw [← h]
    simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have h_step_hyp_13514 : ∀ j μ, μ ∉ matrix_linear_eq_lem_80 p → φ j μ = 0 := by
    intro j μ hμ
    simp [h_step_hyp_7710, ConvexMeasureNs1982.zmodDef_288, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have h_step_hyp_50554 : (fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + (N.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ) = primeSumZmodDef_8 N a c := by
    funext m μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · exact ConvexMeasureNs1982.card_eq_lem_256 H hμ m
    · simp [IsMeasurableCardSumEqZeroPred, hoff _ _ hμ, h_step_hyp_13514 _ _ hμ, primeSumZmodDef_8, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have h_sum_mem_hyp_72 : (fun m μ => IsMeasurableCardSumEqZeroPred n U γ φ m μ + sumDef_426 U γ m μ - (N.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ) =
      sumZmodZmodDef_18 N a c := by
    funext m μ
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · have hle : (N.card : ℝ≥0)⁻¹ * sumDef_426 U γ m μ ≤ IsMeasurableCardSumEqZeroPred n U γ φ m μ + sumDef_426 U γ m μ :=
        (mul_le_of_le_one_left (by positivity) prop_fld_734).trans le_add_self
      have e1 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ConvexMeasureNs1982.card_eq_lem_420 H m hμ)
      have e2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) (ConvexMeasureNs1982.card_eq_lem_256 H hμ m)
      simp only [NNReal.coe_mul, NNReal.coe_add, ConvexMeasureNs1982.card_eq_lem_332 N hk, NNReal.coe_inv,
        NNReal.coe_natCast] at e1 e2
      rw [ConvexMeasureNs1982.sum_mem_lem_904 H m hμ] at e2
      apply NNReal.eq
      rw [NNReal.coe_sub hle, ConvexMeasureNs1982.sum_mem_lem_310 H m hμ]
      simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast]
      linear_combination e2 + e1
    · simp [IsMeasurableCardSumEqZeroPred, hoff _ _ hμ, h_step_hyp_13514 _ _ hμ, sumZmodZmodDef_18, AnalyticZeroFree.core_arithmetic_prop_lem_2, hμ]
  have hT : ∀ s : OnePoint (ZMod p), (zmodDef_332 S n N U γ φ E₁ E₂).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s) =
      zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s := by
    intro s
    rw [h_step_hyp_1748 s, h_sum_mem_hyp_72, h_step_hyp_50554]
  have h_step_hyp_2858 : ∀ s, ConvexMeasureConeNs2 Z (zmodDef_6 p N y s) := fun s => by
    refine ConvexMeasureNs688.core_arithmetic_prop_of_prime_lem_54 (fun v core_arithmetic_eq_lem_15176 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34] using hy w hw
  have h_step_hyp_11366 : ∀ {b e : ℕ → ℝ → ℝ≥0}, ConvexMeasureNs1910 n b → ConvexMeasureNs1910 n e → ∀ (t : OnePoint (ZMod p)) (x : W.M.F),
      ConvexMeasureConeNs2 Z x → tensorLiouvilleDef_126 (zmodDef_164 S n b e E₁ E₂ t) x = 0 := fun hb he t x hx =>
    convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 (ConvexMeasureNs1982.convex_measure_prop_of_zmod_lem_82 S hb he hE t) (ConvexMeasureNs1348.ConvexMeasureConeNs2.convex_measure_prop_of_zmod_lem_134 S hb he hE t) hx
  have h_diff_on_diff_eventually_hyp : ∀ s : OnePoint (ZMod p), tensorLiouvilleDef_126 ((zmodDef_332 S n N U γ φ E₁ E₂).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s))
      ((zmodDef_324 N y).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p s)) ≤ tensorLiouvilleDef_126 (zmodDef_332 S n N U γ φ E₁ E₂) (zmodDef_324 N y) := by
    intro s
    rw [hT s, convex_measure_prop_of_zmod_lem_106, h_step_hyp_11366 hA hC s _ (h_step_hyp_2858 s), convex_measure_eq_lem_500]
    have hpc : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
        0 ≤ tensorLiouvilleDef_126 (γ q.1 q.2 • zmodDef_20 S n N (U q.2) q.1 E₁ E₂) (zmodDef_324 N y) := by
      intro q hq
      rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5064, zmodDef_20, convex_measure_eq_lem_5064]
      refine mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (NNReal.coe_nonneg _) ?_)
      refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_50 N y _)
      refine (Finset.sum_eq_zero fun v core_arithmetic_eq_lem_15176 => Finset.sum_eq_zero fun w _ => ?_).symm
      rw [convex_measure_eq_lem_500]
      exact h_step_hyp_11366 (ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq))
        (ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_60 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq).le) w _ (hy v core_arithmetic_eq_lem_15176)
    have hcc : 0 ≤ tensorLiouvilleDef_126 (zmodDef_324 N y) (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
      rw [convex_measure_eq_lem_500]
      refine le_trans (le_of_eq ?_) (sum_le_of_zmod_lem_36 N y _)
      refine (Finset.sum_eq_zero fun w hw => ?_).symm
      rw [convex_measure_eq_lem_500]
      exact h_step_hyp_11366 hφ hφ _ _ (hy w hw)
    have prod_prop_lem := ConvexMeasureNs1982.sum_le_lem_618 (Finset.range n ×ˢ Finset.univ)
      (fun q : ℕ × ι => γ q.1 q.2 • zmodDef_20 S n N (U q.2) q.1 E₁ E₂) (zmodDef_324 N y)
    unfold zmodDef_332
    refine le_trans (add_nonneg ?_ hcc) (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_lem_500]
    exact (Finset.sum_nonneg hpc).trans prod_prop_lem
  refine ⟨γ, φ, hγ, hφ, fun m μ hμ => ⟨ConvexMeasureNs1982.card_eq_lem_420 H m hμ, ConvexMeasureNs1982.card_eq_lem_256 H hμ m⟩,
    hsfin.box (convex_measure_prop_of_zmod_lem_242 N y).fin, fun s => ?_, fun s => ?_⟩
  · rw [ConvexMeasureNs1422.convex_measure_eq_lem_4980 _ _ _ (h_diff_on_diff_eventually_hyp s), hT s, convex_measure_prop_of_zmod_lem_106]
  have hn : norm_integral_eq_of_measurable_lem (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ^ 2 =
      norm_integral_eq_of_measurable_lem (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s) ^ 2 + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 :=
    ConvexMeasureNs1982.convex_measure_eq_lem_3286 IsConvexMeasureExistsPred82 (ConvexMeasureNs1982.convex_measure_prop_of_zmod_lem_82 S hA hC hE s)
      (ConvexMeasureNs1348.ConvexMeasureConeNs2.convex_measure_prop_of_zmod_lem_134 S hA hC hE s) (h_step_hyp_2858 s)
  have h_step_hyp_26376 : norm_integral_eq_of_measurable_lem (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s) ^ 2 =
      matrixMatrixDef_4 p n (sumZmodZmodDef_18 N a c) (sumZmodZmodDef_18 N a c) + matrixMatrixDef_4 p n (primeSumZmodDef_8 N a c) (primeSumZmodDef_8 N a c) := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_of_zmod_lem_580 S hA hA hC hC hCA hCA hE s
  have h_le_hyp_15198 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ConvexMeasureNs1910 n (IsConvexMeasureLtPred24 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_22 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq)
  have h_ne_zero_hyp_1314 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), ConvexMeasureNs1910 n (IsZmodLtPred2 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) :=
    fun q hq => ConvexMeasureNs1702.convex_measure_prop_of_measurable_lem_66 (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) prop_fld_734
  have h_step_hyp_22144 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (γ q.1 q.2 : ℝ) * (matrixMatrixDef_4 p n (sumZmodZmodDef_18 N a c) (IsConvexMeasureLtPred24 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) +
        matrixMatrixDef_4 p n (primeSumZmodDef_8 N a c) (IsZmodLtPred2 (U q.2) q.1 (N.card : ℝ≥0)⁻¹)) ≤
      (γ q.1 q.2 : ℝ) * ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_20 S n N (U q.2) q.1 E₁ E₂) := by
    intro q hq
    by_cases h0 : γ q.1 q.2 = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    rw [← convex_measure_eq_of_zmod_lem_580 S hA (h_le_hyp_15198 q hq) hC (h_ne_zero_hyp_1314 q hq) hCA (fun i μ _ => ConvexMeasureNs1702.convex_measure_le_lem_1430 h_matrix_eq_hyp_6 i μ) hE s]
    refine convex_measure_prop_of_measurable_card_lem_20 S hW (h_step_hyp_16730 q.2) (hUI q.2) (h_le_hyp_11174 q hq) hk hE ha hc hac (fun v => ω v q.1 q.2)
      (fun v core_arithmetic_eq_lem_15176 μ hμ => hω v core_arithmetic_eq_lem_15176 q.1 q.2 μ hμ) ?_ IsConvexMeasureExistsPred82 hy s
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans one_pos (ConvexMeasureNs1982.measurable_lt_lem_16 hW (hUI q.2 hμ))
    rw [ConvexMeasureNs1982.convex_measure_eq_of_zmod_lem_322 N hω q.1 q.2 hμ0 hμ]
    have hg : ConvexMeasureNs1982.sumZmodZmodDef_12 N ω q.1 q.2 ≠ 0 := by
      intro hg0
      apply h0
      simp only [h_step_hyp_14522, ConvexMeasureNs1982.IsCardZmodZmodLtPred, hg0, zero_div, ite_self]
    exact mul_pos (pos_iff_ne_zero.2 hg) (Real.toNNReal_pos.2 hμ0)
  have hsum := Finset.sum_le_sum h_step_hyp_22144
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have h_step_hyp_3686 : ∑ w ∈ N, (matrixMatrixDef_4 p n (a w) φ + matrixMatrixDef_4 p n (c w) φ) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
      (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (ConvexMeasureNs412.convexMeasureDef_12 (AlgClosureLoc6 p) p) (zmodDef_164 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [ConvexMeasureNs1422.sum_le_lem_1438, Finset.sum_map]
    simp only [ConvexMeasureFrameNs.zmod_mem_lem_34]
    refine Finset.sum_le_sum fun w hw => ?_
    rw [convex_measure_eq_lem_500, ← zmod_eq_lem_828 S hφ hE w]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_lem_500 (zmodDef_164 S n φ φ E₁ E₂ w), convex_measure_eq_of_zmod_lem_580 S (ha w) hφ (hc w) hφ (fun i μ hμ => (hac w i μ hμ).1)
      (fun _ _ _ => le_rfl) hE w, h_step_hyp_11366 hφ hφ w _ (hy w hw), add_zero]
  have h_step_hyp_13630 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N y) := by
    have h1 : norm_integral_eq_of_measurable_lem (zmodDef_324 N y) ^ 2 + ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (y w) (zmodDef_164 S n (a v) (c v) E₁ E₂ v) ≤
        ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
          zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
            (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (zmodDef_324 N y) :=
      sum_le_of_zmod_lem_30 N y fun w => zmodDef_164 S n (a w) (c w) E₁ E₂ w
    have h0 : ∑ v ∈ N, ∑ w ∈ N, tensorLiouvilleDef_126 (y w) (zmodDef_164 S n (a v) (c v) E₁ E₂ v) = 0 :=
      Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w hw => by
        rw [convex_measure_eq_lem_500]
        exact h_step_hyp_11366 (ha v) (hc v) v _ (hy w hw)
    have val_fld_5684 : (fun v => y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂
          zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
            (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) = (fun v => zmodDef_164 S n (a (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂
          (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) := funext fun v => convex_measure_eq_lem_5090 _ _
    have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) = norm_integral_eq_of_measurable_lem (zmodDef_324 N y) := by rw [← convex_measure_prop_of_zmod_lem_106 N y s, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
    rw [val_fld_5684, h0, add_zero, ← h_step_hyp_16176] at h1
    exact h1
  have h_eq_hyp_8882 := sum_mem_lem_1220 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => IsConvexMeasureLtPred24 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hA h_le_hyp_15198 hφ (fun i => ConvexMeasureNs1982.card_sum_mem_lem_2 H i)
  have h_le_hyp_7496 := sum_mem_lem_1220 (Finset.range n ×ˢ Finset.univ) (fun q => γ q.1 q.2)
    (fun q => IsZmodLtPred2 (U q.2) q.1 (N.card : ℝ≥0)⁻¹) hC h_ne_zero_hyp_1314 hφ (fun i => ConvexMeasureNs1982.card_sum_mem_lem_22 H i)
  beta_reduce at h_eq_hyp_8882 h_le_hyp_7496
  have h_eq_hyp_3888 := sum_mem_of_zmod_lem_18 H hφ hA hC
  rw [hn, h_step_hyp_26376]
  linarith

end AnalyticZeroFree.Cone
