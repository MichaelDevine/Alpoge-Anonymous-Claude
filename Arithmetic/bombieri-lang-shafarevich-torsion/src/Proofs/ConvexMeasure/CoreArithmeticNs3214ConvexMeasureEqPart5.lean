import Proofs.ConvexMeasure.ConvexMeasureNs1100ProdEq6

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214
open ConvexMeasureNs1100

theorem convex_measure_eq_lem_2900 : PolynomialRingsNs32 → IsNormExistsPred64 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ matrix_eq_zero_lem_168
  have matrix_linear_le_lem_2338 : ∀ l, IsDetLtPred (c l) := fun l => ((H.D1 n Z).1 _ (hp.artin_galois_prop_lem_1672 l)).1
  have t1 : ∀ l, ConvexMeasureNs42 (A l) (prod_eq_lem_6 V (χ l)) := fun l => convex_measure_eq_lem_7090 (hp.test l)
  have mvpolyPolyIdealDef_142 : ∀ l, ConvexMeasureNs42 (A l) (matrixLinearDef_510 G (χ l)) := fun l => deriv_eq_lem_568 (hp.test l)
  choose C0 p0 h0 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, polynomialRingsDef_692, ac⟩ := (H.CoreArithmeticNs2762 n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.MatrixLinearNs238 n V G Z).2.1 (c l) (matrix_linear_le_lem_2338 l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.CoreArithmeticNs3312.2 n (V →L[ℂ] V) (A l) (c l).target (G.convexMeasureDef_672 a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 polynomialRingsDef_692).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (convex_measure_eq_lem_5462 (mvpolyPolyIdealDef_142 l) (tβ l).2.1).1 (t1 l)
  choose ArtinGaloisNs674 p2 h2 using fun l => H.ConvexMeasureNs1902 n V G Z K (c l) (A l) _ _ (matrix_linear_le_lem_2338 l) (hp.sub l) (mvpolyPolyIdealDef_142 l) (convex_measure_eq_lem_5462 (t1 l) (tβ l).2.1).2
  choose C core_arithmetic_eq_lem_23628 using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + ArtinGaloisNs674 l * 1), fun k u => ?_⟩
  have tm := convex_measure_eq_lem_782 H G hκ (expDef_4 k)
  have core_arithmetic_eq_lem_23628 := fun l => core_arithmetic_eq_lem_23628 l _ (expDef_4 k)
  have matrix_eq_zero_lem_168 := @sum_eq_lem_1426 _ _ _ _ _ _ K _ _ _ _ _ matrix_eq_zero_lem_168 k
  generalize (integralDef_4 κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm core_arithmetic_eq_lem_23628 matrix_eq_zero_lem_168
  have lF : ∀ l, PolynomialRingsChainNs4 fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, tensor_liouville_prop_lem_228⟩ := tm _ _ (cont_eq_lem_34 (tβ l) hf.2.1)
    refine ⟨⟨_, convex_measure_eq_lem_6460 (cont_eq_lem_34 (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', tensor_liouville_prop_lem_228 _ _ t (cont_eq_lem_34 (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose MatrixLinearNs766 n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose PolynomialRingsNs1846 n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose PolynomialRingsNs1210 polynomial_rings_not_lem_24 e2 using fun l => h2 l _ 1 zero_le_one tm
  choose PolynomialRingsNs1130 convexMeasureDef_106 matrix_linear_eq_lem_9940 using fun l => h0 l _ _ (abs_nonneg (C l)) (abs_eq_lem_1352 (G := G) H (lF l) (core_arithmetic_eq_lem_23628 l))
  have sp : ∀ l α, core_arithmetic_eq_of_matrix_lem_232 G (c l) α (fun f y => β l y (M f y)) (prod_eq_lem_6 V (χ l)) (K.ι u) =
      core_arithmetic_eq_of_matrix_lem_232 G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (prod_eq_lem_6 V (χ l)) (K.ι u) +
        core_arithmetic_eq_of_matrix_lem_232 G (c l) α (fun f => M fun z => β l z (f z)) (prod_eq_lem_6 V (χ l)) (K.ι u) := fun l α =>
    convex_measure_eq_lem_7030 (funext fun y => (sub_add_cancel _ _).symm)
  have witt_subspace_eq_lem_336 : ∀ l, K.ι (b (MatrixLinearNs766 l u)) = core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) (fun f y => β l y (M f y)) (prod_eq_lem_6 V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold core_arithmetic_eq_of_matrix_lem_232 ConvexMeasureNs1070.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (convexMeasureDef_260 (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (matrix_linear_le_lem_2338 l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (convexMeasureDef_260 (c l) (c l x)) * β l (c l x) = a x * G.Γ (convexMeasureDef_260 (c l) (c l x)) := by
          rw [eβ l _ hx, ConvexMeasureNs1070.convexMeasureDef_672, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [prod_eq_lem_6, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have core_arithmetic_exists_lem_182 : ∀ l, K.ι (MatrixLinearNs766 l (b u)) = core_arithmetic_eq_of_matrix_lem_232 G (c l) (prod_eq_lem_6 V (χ l)) (fun f => M fun z => β l z (f z)) (prod_eq_lem_6 V (χ l)) (K.ι u) := fun l => by
    have : (fun z => prod_eq_lem_6 V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (prod_eq_lem_6 V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [prod_eq_lem_6, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold core_arithmetic_eq_of_matrix_lem_232
    rw [this]
  have e : ∀ l, K.d (b (MatrixLinearNs766 l u) - MatrixLinearNs766 l (b u)) = (PolynomialRingsNs1130 l + PolynomialRingsNs1846 l - PolynomialRingsNs1210 l) u := fun l => K.inj (by
    rw [convex_measure_eq_lem_1108 H K (matrix_linear_le_lem_2338 l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, matrix_linear_eq_lem_9940, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [matrix_eq_zero_lem_168 e0, matrix_eq_zero_lem_168 e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (convexMeasureDef_106 l) (n1 l)) (polynomial_rings_not_lem_24 l)) u

end ProjectiveVarieties.CoreArithmeticNs3214
