import Proofs.ConvexMeasure.ConvexMeasureNs1100ProdEq6

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ConvexMeasureNs1100

theorem convex_measure_eq_lem_6344 : PolynomialRingsNs32 → IsNormEventuallyPred4 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ matrix_eq_zero_lem_168
  have matrix_linear_le_lem_2338 : ∀ l, IsDetLtPred (c l) := fun l => ((H.D1 n Z).1 _ (hp.artin_galois_prop_lem_1672 l)).1
  have t1 : ∀ l, ConvexMeasureNs42 (A l) (prod_eq_lem_6 V (χ l)) := fun l => convex_measure_eq_lem_7090 (hp.test l)
  have mvpolyPolyIdealDef_142 : ∀ l, ConvexMeasureNs42 (A l) (matrixLinearDef_510 G (χ l)) := fun l => deriv_eq_lem_568 (hp.test l)
  choose C0 p0 h0 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (mvpolyPolyIdealDef_142 l) (t1 l)
  choose ArtinGaloisNs674 p2 h2 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) (mvpolyPolyIdealDef_142 l)
  obtain ⟨C, h5⟩ := H.ArtinGaloisNs896.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) id (prod_eq_lem_6 V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) id (prod_eq_lem_6 V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (matrix_linear_le_lem_2338 l) h).1
        simp only [core_arithmetic_eq_of_matrix_lem_232, ConvexMeasureNs1070.ext, Set.indicator_of_mem h, id, prod_eq_lem_6, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [core_arithmetic_eq_of_matrix_lem_232, ConvexMeasureNs1070.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (ArtinGaloisNs674 l + C1 l)) * |C|)] with k matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986
  have mvpolyPolyDef_720 : IsConvexMeasureExistsPred112 (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (expDef_4 k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (expDef_4 k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (expDef_4 k).le
  choose IsPolynomialRingsExistsPred146 n0 e0 using fun l => h0 l _ _ pos mvpolyPolyDef_720
  choose MatrixLinearNs1718 n1 e1 using fun l => h1 l _ _ pos mvpolyPolyDef_720
  choose WittSubspaceNs1126 polynomial_rings_not_lem_24 e2 using fun l => h2 l _ _ pos mvpolyPolyDef_720
  refine ⟨∑ l, IsPolynomialRingsExistsPred146 l, ∑ l, (WittSubspaceNs1126 l - MatrixLinearNs1718 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (polynomial_rings_not_lem_24 l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) (integralDef_4 κ (1 / ((k : ℝ) + 1))) (prod_eq_lem_6 V (χ l)) (K.ι u) -
        core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) id (prod_eq_lem_6 V (χ l)) (K.ι u) = K.ι (K.d (IsPolynomialRingsExistsPred146 l u) + IsPolynomialRingsExistsPred146 l (K.d u) + (WittSubspaceNs1126 l - MatrixLinearNs1718 l) u) := fun l => by
      have q := (h5 _ (expDef_4 k) _ _ (cont_subset_lem H K (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        convex_measure_eq_lem_1108 H K (matrix_linear_le_lem_2338 l) (hp.sub l) (hp.test l) (t1 l) (diff_deriv_eq_lem_8 mvpolyPolyDef_720) (e0 l u), e0, e1, e2,
        convex_measure_eq_lem_7030 (F := integralDef_4 κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.IsConvexMeasureEqPred148 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.IsConvexMeasureEqPred148 f))
          (F₂ := id) (eq_add_of_sub_eq q),
        convex_measure_eq_lem_7030 (F := fun f => G.IsConvexMeasureEqPred148 (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.IsConvexMeasureEqPred148 f))
          (F₁ := fun f => G.IsConvexMeasureEqPred148 (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.IsConvexMeasureEqPred148 f)) rfl,
        convex_measure_eq_lem_7000 H K (matrix_linear_le_lem_2338 l) (hp.sub l) (hp.test l) (diff_deriv_eq_lem_8 mvpolyPolyDef_720)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, IsPolynomialRingsExistsPred146 l) u) + (∑ l, IsPolynomialRingsExistsPred146 l) (K.d u) + (∑ l, (WittSubspaceNs1126 l - MatrixLinearNs1718 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, matrix_eq_zero_lem_168]

end ProjectiveVarieties.CoreArithmeticNs3214
