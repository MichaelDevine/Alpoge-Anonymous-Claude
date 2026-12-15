module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumMem1540
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinear314
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLePred66
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodEq1074
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618LimitsCoreArithmeticEq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart55
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MeasurableEq68
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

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

private theorem convex_measure_le_of_zmod_lem_142 {a c a' c' : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (ha' : ConvexMeasureNs1910 n a') (hc' : ConvexMeasureNs1910 n c') (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : OnePoint (ZMod p)) :
    dist (zmodDef_164 S n a c E₁ E₂ v) (zmodDef_164 S n a' c' E₁ E₂ v) ≤ √(finrankSubmoduleLogDef p n a a') + √(finrankSubmoduleLogDef p n c c') := by
  have hl := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE v).1
  have h1 := convex_measure_eq_lem_4504 S ha ha' hl.computable_eq_lem_10
  have h2 := convex_measure_eq_lem_4504 S hc hc' hl.snd
  unfold zmodDef_164 convexMeasureDef_462
  refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ?_ ?_)
  · rw [← h1, Real.sqrt_sq dist_nonneg]
  · rw [← h2, Real.sqrt_sq dist_nonneg]

private theorem convex_measure_eq_of_zmod_lem_568 {A C : ℕ → ℝ → ℝ≥0} (hA : ConvexMeasureNs1910 n A) (hC : ConvexMeasureNs1910 n C)
    (hCA : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, C i μ ≤ A i μ) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v))
    (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_164 S n A C E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ^ 2 = matrixMatrixDef_4 p n A A + matrixMatrixDef_4 p n C C + norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  have hfix : ConvexMeasureConeNs2 Z (zmodDef_6 p N y s) := by
    refine ConvexMeasureNs688.core_arithmetic_prop_of_prime_lem_54 (fun v core_arithmetic_eq_lem_15176 => ?_) _
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    simpa only [ConvexMeasureFrameNs.zmod_mem_lem_34] using hy w hw
  have core_arithmetic_prop_lem_2620 : ConvexMeasureConeNs14 (zmodDef_164 S n A C E₁ E₂ s) := by
    unfold zmodDef_164 convexMeasureDef_462
    exact MatrixLinearNs1650.CoreArithmeticNs74.core_arithmetic_eq_lem_20798 (convex_measure_eq_lem_180 S hA) (convex_measure_eq_lem_180 S hC) (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
  have h_step_hyp_3988 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (zmodDef_164 S n A C E₁ E₂ s) := by
    have hu := (matrix_linear_prop_of_zmod_lem_22 (p := p) hE s).1
    exact ConvexMeasureNs448.convex_measure_eq_lem_178 (ConvexMeasureConeNs2.mono (ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 S hA (MatrixLinearNs1134.computable_eq_lem_10 hu)) (ConvexMeasureNs1982.convex_measure_prop_of_zmod_lem_32 E₁ E₂ s).1)
      (ConvexMeasureConeNs2.mono (ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 S hC (MatrixLinearNs1134.snd hu)) (ConvexMeasureNs1982.convex_measure_prop_of_zmod_lem_32 E₁ E₂ s).2)
  have h0 : tensorLiouvilleDef_126 (zmodDef_164 S n A C E₁ E₂ s) (zmodDef_6 p N y s) = 0 := convex_measure_eq_zero_lem_192 IsConvexMeasureExistsPred82 core_arithmetic_prop_lem_2620 h_step_hyp_3988 hfix
  have hn : norm_integral_eq_of_measurable_lem (zmodDef_164 S n A C E₁ E₂ s) ^ 2 = matrixMatrixDef_4 p n A A + matrixMatrixDef_4 p n C C := by
    rw [← convex_measure_eq_zero_lem_266]
    exact convex_measure_eq_of_zmod_lem_580 S hA hA hC hC hCA hCA hE s
  rw [CoreArithmeticNs3666.convex_measure_le_lem_3988, h0, hn]
  ring

private theorem convex_measure_le_of_abs_lem_18 {a a' : ℕ → ℝ → ℝ≥0} {δ : ℝ}
    (h : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, |(a m μ : ℝ) - a' m μ| ≤ δ) : finrankSubmoduleLogDef p n a a' ≤ n * δ ^ 2 * (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) := by
  have hfin : IsFiniteMeasure (zmodDef_38 p) := MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := measurable_eq_lem_68
  have key : ∀ i, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i)) ≤ δ ^ 2 * (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) := by
    intro i
    unfold primeIntegralPrimeDef_4
    have hle : ∀ μ, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ≥0) : ℝ) - (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i) μ : ℝ≥0)) ^ 2 ≤
        (matrix_linear_eq_lem_80 p).indicator (fun _ => δ ^ 2) μ := by
      intro μ
      by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
      · simp only [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_mem hμ]
        have := h i μ hμ
        nlinarith [abs_le.1 this, sq_abs ((a i μ : ℝ) - a' i μ)]
      · simp [AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_of_notMem hμ]
    calc ∫ μ, (((AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i) μ : ℝ≥0) : ℝ) - (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i) μ : ℝ≥0)) ^ 2 ∂zmodDef_38 p
        ≤ ∫ μ, (matrix_linear_eq_lem_80 p).indicator (fun _ => δ ^ 2) μ ∂zmodDef_38 p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _)
            ((integrable_const (δ ^ 2)).indicator h_step_hyp_47430) (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) := by
          rw [integral_indicator_const _ h_step_hyp_47430, smul_eq_mul, mul_comm]
  unfold finrankSubmoduleLogDef
  calc ∑ i ∈ Finset.range n, primeIntegralPrimeDef_4 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a i)) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a' i))
      ≤ ∑ i ∈ Finset.range n, δ ^ 2 * (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) := Finset.sum_le_sum fun i _ => key i
    _ = n * δ ^ 2 * (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) := by simp [mul_assoc]

theorem convex_measure_eq_of_card_zmod_lem_2 (hW : IsConvexMeasureIffPred8) {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ v, ConvexMeasureNs1910 n (a v))
    (hc : ∀ v, ConvexMeasureNs1910 n (c v)) (hac : ∀ v i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ)
    (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Indep (mvpoly_poly_eq_lem_28 E₁ E₂) Z)
    {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z (y v)) (s : OnePoint (ZMod p)) :
    dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ^ 2 ≤ primeZmodDef_24 p n N a c := by
  obtain ⟨K, hK⟩ := abs_zmod_le_lem_16 (N := N) hW ha hc hac
  set L : ℝ := (zmodDef_38 p).real (matrix_linear_eq_lem_80 p) with hL
  set D : ℝ := dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
    (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) with hD
  have key : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      D ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + √(primeZmodDef_24 p n N a c + K * δ) + 2 * √(K * δ) ∧
        0 ≤ primeZmodDef_24 p n N a c + K * δ := by
    intro δ hδ hδ1
    obtain ⟨ι, hι, U, a', c', h_step_hyp_16730, prop_fld_1338, hUc, -, hst, hint, h_step_hyp_47996, -, hconst, -⟩ :=
      MeasurableDisjointZmodStruct (p := p) (n := n) hW ha hc hac hδ (κ := Empty) Empty.elim (fun k => k.elim)
    have ha' : ∀ v, ConvexMeasureNs1910 n (a' v) := fun v => (hst v).1
    have hc' : ∀ v, ConvexMeasureNs1910 n (c' v) := fun v => (hst v).2
    obtain ⟨γ, φ, hγ, hφ, -, hfin, h_step_hyp_26934, hnorm⟩ :=
      convex_measure_prop_of_measurable_disjoint_lem S hW ha' hc' hint hk hE h_step_hyp_16730 prop_fld_1338 hUc (fun v _ m i => hconst v m i) IsConvexMeasureExistsPred82 hy
    have hUI : ∀ i, U i ⊆ matrix_linear_eq_lem_80 p := fun i => hUc ▸ Set.subset_iUnion U i
    obtain ⟨hsfin, -, -, h_deg_hyp_4⟩ := zmod_prop_of_measurable_disjoint_lem S hW hk hE h_step_hyp_16730 prop_fld_1338 hUI γ hγ hφ
    have IsPolyCoeffNatDegLePred6 := h_deg_hyp_4 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
    have prod_prop_lem := ConvexMeasureNs1422.convex_measure_le_lem_2942 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
      hsfin (convex_measure_prop_of_zmod_lem_242 N y).fin
    have hn := hnorm s
    have H' : ConvexMeasureNs1422.ConvexMeasureNs996 (N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p)) (fun v => zmodDef_164 S n (a' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) (c' (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v)) E₁ E₂ (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v) ⊞₂ y (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) v))
        (zmodDef_324 N fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) := convex_measure_prop_of_zmod_lem_242 N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v)
    have h_eq_hyp_418 := H'.coreArithmeticDef_2430 hfin
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 (s := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s), h_step_hyp_26934 s] at h_eq_hyp_418
    have hfd := ConvexMeasureNs1422.core_arithmetic_le_lem_2512 (zmodDef_332 S n N U γ φ E₁ E₂ ⊞₂ zmodDef_324 N y)
      (zmodDef_324 N fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)
    rw [h_step_hyp_26934 s, convex_measure_prop_of_zmod_lem_106] at hfd
    have h_eq_hyp_2362 : norm_integral_eq_of_measurable_lem (zmodDef_324 N fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) =
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := by
      rw [← convex_measure_prop_of_zmod_lem_106, ConvexMeasureNs1422.convex_measure_eq_lem_4080]
    rw [h_eq_hyp_2362] at h_eq_hyp_418
    have mvpoly_poly_ideal_exists_lem_42 := sum_integral_le_of_zmod_lem S ha' hc' (fun v i μ hμ => (hint v i μ hμ).1) hE IsConvexMeasureExistsPred82 hy s
    rw [← sum_integral_mem_lem_34 hW ha' hc' hint] at mvpoly_poly_ideal_exists_lem_42
    have hA' := convex_measure_prop_lem_1662 (N := N) hW ha' hc' hint
    have hC' := convex_measure_prop_lem_330 (N := N) hW ha' hc' hint
    have hT' := convex_measure_eq_of_zmod_lem_568 S hA' hC' (fun i μ hμ => (convex_measure_le_lem_2874 (N := N) hW ha' hc' hint i μ hμ).1) hE IsConvexMeasureExistsPred82 hy s
    have h_step_hyp_30420 : dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ^ 2 ≤ primeZmodDef_24 p n N a' c' := by
      rw [dist_comm]
      have h0 : 0 ≤ dist (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s)
          (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) := dist_nonneg
      nlinarith [hfd, h_eq_hyp_418, mvpoly_poly_ideal_exists_lem_42, hT', IsPolyCoeffNatDegLePred6, prod_prop_lem, hn]
    obtain ⟨witt_subspace_eq_lem_1574, hKA, hKC⟩ := hK δ hδ hδ1 a' c' ha' hc' hint h_step_hyp_47996
    have h_step_hyp_4904 : 0 ≤ primeZmodDef_24 p n N a c + K * δ := by
      have := abs_le.1 witt_subspace_eq_lem_1574
      nlinarith [sq_nonneg (dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s))]
    refine ⟨?_, h_step_hyp_4904⟩
    have d1 : dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
        (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s) ≤ (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
      have h1 := ConvexMeasureNs1422.core_arithmetic_le_lem_2512 (zmodDef_324 N fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v)
        (zmodDef_324 N fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) (s := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) s)
      rw [convex_measure_prop_of_zmod_lem_106, convex_measure_prop_of_zmod_lem_106] at h1
      have h2 := (convex_measure_prop_of_zmod_lem_242 N fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v).integral_le_lem H'
      rw [Finset.sum_map] at h2
      simp only [ConvexMeasureFrameNs.zmod_mem_lem_34] at h2
      refine h1.trans (h2.trans ?_)
      have norm_le_lem_26 : ∑ _v ∈ N, 2 * √(n * δ ^ 2 * L) = (N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [← norm_le_lem_26]
      refine Finset.sum_le_sum fun v _ => ?_
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero]
      refine (convex_measure_le_of_zmod_lem_142 S (ha v) (hc v) (ha' v) (hc' v) hE v).trans ?_
      rw [two_mul]
      exact add_le_add
        (Real.sqrt_le_sqrt (convex_measure_le_of_abs_lem_18 fun m μ hμ => (h_step_hyp_47996 v m μ hμ).1))
        (Real.sqrt_le_sqrt (convex_measure_le_of_abs_lem_18 fun m μ hμ => (h_step_hyp_47996 v m μ hμ).2))
    have d2 : dist (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
        (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ≤
          √(primeZmodDef_24 p n N a c + K * δ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (h_step_hyp_30420.trans (by linarith [(abs_le.1 witt_subspace_eq_lem_1574).2]))
    have d3 : dist (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s)
        (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s) ≤ 2 * √(K * δ) := by
      refine (CoreArithmeticNs3666.convex_measure_eq_lem_7224 _ _ _ _).trans ?_
      rw [dist_self, add_zero, two_mul]
      refine (convex_measure_le_of_zmod_lem_142 S hA' hC' (convex_measure_prop_lem_1662 hW ha hc hac) (convex_measure_prop_lem_330 hW ha hc hac) hE s).trans ?_
      exact add_le_add (Real.sqrt_le_sqrt hKA) (Real.sqrt_le_sqrt hKC)
    have := dist_triangle4 (zmodDef_6 p N (fun v => zmodDef_164 S n (a v) (c v) E₁ E₂ v ⊞₂ y v) s)
      (zmodDef_6 p N (fun v => zmodDef_164 S n (a' v) (c' v) E₁ E₂ v ⊞₂ y v) s)
      (zmodDef_164 S n (sumZmodZmodDef_18 N a' c') (primeSumZmodDef_8 N a' c') E₁ E₂ s ⊞₂ zmodDef_6 p N y s)
      (zmodDef_164 S n (sumZmodZmodDef_18 N a c) (primeSumZmodDef_8 N a c) E₁ E₂ s ⊞₂ zmodDef_6 p N y s)
    rw [hD]
    linarith
  have hD0 : 0 ≤ D := dist_nonneg
  set F : ℝ → ℝ := fun δ => (max (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0) ^ 2 - K * δ
    with hF
  have hFc : Continuous F := by
    rw [hF]
    fun_prop
  have hF0 : F 0 = D ^ 2 := by
    simp [hF, hD0]
  have hlim : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds (D ^ 2)) := by
    rw [← hF0]
    exact hFc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), F δ ≤ primeZmodDef_24 p n N a c := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with δ hδ
    obtain ⟨h1, h2⟩ := key δ hδ.1 hδ.2.le
    simp only [hF]
    rcases le_total (D - ((N.card : ℝ) * (2 * √(n * δ ^ 2 * L)) + 2 * √(K * δ))) 0 with hle | hle
    · rw [max_eq_right hle]
      nlinarith
    · rw [max_eq_left hle]
      have hs := Real.sq_sqrt h2
      have hs0 := Real.sqrt_nonneg (primeZmodDef_24 p n N a c + K * δ)
      nlinarith
  exact le_of_tendsto hlim matrix_linear_eq_of_mvpoly_poly_lem_12

end AnalyticZeroFree.Cone
