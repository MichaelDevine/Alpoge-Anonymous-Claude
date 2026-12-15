import Proofs.ConvexMeasure.ConvexMeasureNs1100ProdEq6

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ConvexMeasureNs1100

theorem convex_measure_eq_lem_6010 : PolynomialRingsNs32 → IsNormExistsPred94 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ matrix_eq_zero_lem_168
  have matrix_linear_le_lem_2338 : ∀ l, IsDetLtPred (c l) := fun l => ((H.D1 n Z).1 _ (hp.artin_galois_prop_lem_1672 l)).1
  have t1 : ∀ l, ConvexMeasureNs42 (A l) (prod_eq_lem_6 V (χ l)) := fun l => convex_measure_eq_lem_7090 (hp.test l)
  have mvpolyPolyIdealDef_142 : ∀ l, ConvexMeasureNs42 (A l) (matrixLinearDef_510 G (χ l)) := fun l => deriv_eq_lem_568 (hp.test l)
  choose C0 p0 h0 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (mvpolyPolyIdealDef_142 l) (t1 l)
  choose ArtinGaloisNs674 p2 h2 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) (mvpolyPolyIdealDef_142 l)
  have tm := fun k => convex_measure_eq_lem_782 H G hκ (expDef_4 k)
  choose MatrixLinearNs766 n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose PolynomialRingsNs1846 n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose PolynomialRingsNs1210 polynomial_rings_not_lem_24 e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => convex_measure_eq_lem_1108 H K (matrix_linear_le_lem_2338 l) (hp.sub l) (hp.test l) (t1 l) (diff_deriv_eq_lem_8 (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + ArtinGaloisNs674 l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.ArtinGaloisNs896.2 n V G κ hκ
    have e : ∀ l, K.d (MatrixLinearNs766 k l u) - MatrixLinearNs766 k l (K.d u) = (PolynomialRingsNs1846 k l + PolynomialRingsNs1210 k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        convex_measure_eq_lem_5434 (F := fun f => G.IsConvexMeasureEqPred148 (integralDef_4 κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => integralDef_4 κ (1 / ((k : ℝ) + 1)) (G.IsConvexMeasureEqPred148 f))
          (h5 _ (expDef_4 k) _ _ (cont_subset_lem H K (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        convex_measure_eq_lem_7000 H K (matrix_linear_le_lem_2338 l) (hp.sub l) (hp.test l) (diff_deriv_eq_lem_8 (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [sum_eq_lem_1426 K matrix_eq_zero_lem_168 (e0 k), sum_eq_lem_1426 K matrix_eq_zero_lem_168 (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (polynomial_rings_not_lem_24 k l)) u
  · obtain ⟨C, core_arithmetic_eq_lem_23628⟩ := (H.E6 n V G κ hκ).2 _ (expDef_4 k)
    choose PolynomialRingsNs1130 convexMeasureDef_106 matrix_linear_eq_lem_9940 using fun l => h0 l _ _ (abs_nonneg C) (abs_eq_lem_1352 (G := G) H (diff_deriv_eq_lem_8 (tm k)) fun A f hf => (core_arithmetic_eq_lem_23628 A f hf).1)
    refine ⟨‖∑ l, (PolynomialRingsNs1130 l + PolynomialRingsNs1846 k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (MatrixLinearNs766 k l u) = (PolynomialRingsNs1130 l + PolynomialRingsNs1846 k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, matrix_linear_eq_lem_9940, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [sum_eq_lem_1426 K matrix_eq_zero_lem_168 (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end ProjectiveVarieties.CoreArithmeticNs3214
