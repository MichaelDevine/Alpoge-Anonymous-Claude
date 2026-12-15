module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeSumExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeCardLe970
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ZmodZmod206

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 AnalyticZeroFree.Cone AnalyticZeroFree.ConvexMeasureNs2138 AnalyticZeroFree.ConvexMeasureNs444

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (PolynomialRingsNs2078 : WittSubspaceNs1120 D)

theorem sqrt_abs_le_lem_2 {t lam e MatrixLinearNs1520 : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : MeasurableStruct6 t lam e MatrixLinearNs1520 k i₀ n om)
    {h_step_hyp_41600 h_zmod_hyp_8 : towerBound → ZMod (p ^ n)} (h_step_hyp_59994 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 h_step_hyp_41600 h_zmod_hyp_8)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : ZmodStruct12 PolynomialRingsNs2078 n h_step_hyp_41600 h_zmod_hyp_8 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → towerBound → ZMod (p ^ n))
    (hF : ∀ v ∈ N, ConvexMeasureNs2250 h_step_hyp_41600 h_zmod_hyp_8 v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, ConvexMeasureNs956 (y v))
    (B : OnePoint (ZMod p) → WittSubspaceNs122) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L v) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' v)) ⊞₂ y v) ⊞₂
      (CoreArithmeticNs2462.mvpolyPolyDef_720 e).toNNReal • (B v).mvpoly_poly_eq_lem_14 W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((zmodDef_324 N z).convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) (convexMeasureDef_338 e om) h_step_hyp_41600 h_zmod_hyp_8 ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (norm_integral_eq_of_measurable_lem (zmodDef_324 N z) ^ 2 - lam ^ 2 * (matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) +
        matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p with hR
  set G := matrixMatrixDef_4 p n (convexMeasureDef_218 t lam e om) (convexMeasureDef_218 t lam e om) + matrixMatrixDef_4 p n (convexMeasureDef_338 e om) (convexMeasureDef_338 e om) with hG
  set coreArithmeticDef_2492 := mass_2 p n (convexMeasureDef_218 t lam e om) + mass_2 p n (convexMeasureDef_338 e om) with hmb
  set mvpolyPolyDef_720 := CoreArithmeticNs2462.mvpolyPolyDef_720 e with h_step_hyp_7972
  have ht : 0 < t := h.convex_measure_le_lem_750
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have val_fld_4140 : 0 < lam := by rw [h.log_abs_sum_mem_lem_4]; positivity
  have h_step_hyp_44052 : 0 ≤ mvpolyPolyDef_720 := by rw [h_step_hyp_7972, CoreArithmeticNs2462.mvpolyPolyDef_720]; linarith [h.polynomial_rings_lt_lem_40]
  have h_coeff_eq_hyp_2 : mvpolyPolyDef_720 ≤ 1 := by rw [h_step_hyp_7972, CoreArithmeticNs2462.mvpolyPolyDef_720]; linarith [h.tot_deg_le_lem_36]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ val_fld_4140.le
  have h_eq_hyp_1070 : ((mvpolyPolyDef_720.toNNReal : ℝ≥0) : ℝ) = mvpolyPolyDef_720 := Real.coe_toNNReal _ h_step_hyp_44052
  obtain ⟨h_le_hyp_5052, hsY⟩ := convex_measure_prop_lem_68 h
  set x0 := zmodDef_164 PolynomialRingsNs2078 n (convexMeasureDef_218 t lam e om) (convexMeasureDef_338 e om) h_step_hyp_41600 h_zmod_hyp_8 ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : norm_integral_eq_of_measurable_lem x0 ^ 2 = G := Cone.CoreArithmeticNs2430.convex_measure_eq_of_zmod_lem_310 PolynomialRingsNs2078 h_le_hyp_5052 hsY h_step_hyp_59994 _
  have h_ne_zero_hyp_1506 : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt h_ne_zero_hyp_1506
  have hnx : norm_integral_eq_of_measurable_lem x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _)]
  have h_step_hyp_40234 : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have coreArithmeticDef_2740 : ∀ u ∈ N, ∀ v : OnePoint (AlgClosureLoc6 p),
      ConvexMeasureNs1422.convex_measure_le_lem_46 v (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u))) T.b.η -
          t * mvpolyPolyDef_720 * (coreArithmeticDef_2492 + δ) ≤
        ConvexMeasureNs1422.convex_measure_le_lem_46 v (t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u)) ⊞₂ y u) ⊞₂
          mvpolyPolyDef_720.toNNReal • (B u).mvpoly_poly_eq_lem_14 W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_5054 t.toNNReal ((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u)) ⊞₂ y u),
      CoreArithmeticNs3666.convex_measure_eq_lem_5054 t.toNNReal (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u)) (y u)]
    have e1 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 T.b.η v
      (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • mvpolyPolyDef_720.toNNReal • (B u).mvpoly_poly_eq_lem_14 W)
    have e2 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 T.b.η v
      (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂ primeZmodDef_20 PolynomialRingsNs2078 n om (L' u))) (t.toNNReal • y u)
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, CoreArithmeticNs3666.convex_measure_eq_lem_1146, hT] at e2
    rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, ConvexMeasureNs1422.convex_measure_eq_zero_lem_714, CoreArithmeticNs3666.convex_measure_eq_lem_1146, CoreArithmeticNs3666.convex_measure_eq_lem_1146, hT, h_eq_hyp_1070] at e1
    have h1 : 0 ≤ t * tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * mvpolyPolyDef_720 * (-mass_2 p n (convexMeasureDef_218 t lam e om) - mass_2 p n (convexMeasureDef_338 e om) - δ) ≤
        t * mvpolyPolyDef_720 * tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ ((B u).mvpoly_poly_eq_lem_14 W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le h_step_hyp_44052)
    rw [hmb]
    linarith
  set convexMeasureDef_462 : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L u) ⊞₂
    primeZmodDef_20 PolynomialRingsNs2078 n om (L' u)) ⊞₂ y u) ⊞₂ mvpolyPolyDef_720.toNNReal • (B u).mvpoly_poly_eq_lem_14 W) with val_fld_5684
  have tensorLiouvilleDef_128 := T.prop_fld_118 N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, ConvexMeasureNs1422.convex_measure_le_lem_46 v (t.toNNReal • (primeZmodDef_20 PolynomialRingsNs2078 n (wittSubspaceDef_610 om n) (L (Function.invFun R v)) ⊞₂
        primeZmodDef_20 PolynomialRingsNs2078 n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * mvpolyPolyDef_720 * (coreArithmeticDef_2492 + δ) ≤
      ∑ v ∈ N.map R, ConvexMeasureNs1422.convex_measure_le_lem_46 v (convexMeasureDef_462 (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [hinv]
    exact coreArithmeticDef_2740 u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have core_arithmetic_eq_lem_17526 : (k : ℝ) * (t * mvpolyPolyDef_720 * (coreArithmeticDef_2492 + δ)) = lam * mvpolyPolyDef_720 * (coreArithmeticDef_2492 + δ) := by rw [h.log_abs_sum_mem_lem_4]; ring
  have IsPolyCoeffNatDegLePred6 : lam * (G - ε₁ - mvpolyPolyDef_720 * δ) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map R) (fun v => convexMeasureDef_462 (Function.invFun R v)) T.b.η := by
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs at tensorLiouvilleDef_128 ⊢
    rw [← h_step_hyp_7972, ← hmb] at tensorLiouvilleDef_128
    linarith
  set ξ := lam.toNNReal • T.b.η with h_step_hyp_45016
  have hξ : ξ.ConvexMeasureNs310 := T.b.convex_measure_eq_lem_2858.smul _
  have hfb : dist (T.b.η.convex_measure_eq_lem_120 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.zmod_le_fld_6 _
  have h_le_hyp_8626 : norm_integral_eq_of_measurable_lem T.b.η ≤ s + ε₁ := by
    rw [← ConvexMeasureNs1422.convex_measure_eq_lem_4080 T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]
    linarith [dist_triangle (T.b.η.convex_measure_eq_lem_120 (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have h_le_hyp_4676 : norm_integral_eq_of_measurable_lem ξ ≤ lam * (s + ε₁) := by
    rw [h_step_hyp_45016, CoreArithmeticNs3666.convex_measure_eq_lem_6884, hL]
    exact mul_le_mul_of_nonneg_left h_le_hyp_8626 val_fld_4140.le
  have hx : dist (ξ.convex_measure_eq_lem_120 (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [h_step_hyp_45016, ConvexMeasureNs1422.convex_measure_le_lem_1786, CoreArithmeticNs3666.convex_measure_eq_zero_lem, hL]
    exact mul_le_mul_of_nonneg_left hfb val_fld_4140.le
  have hD : lam ^ 2 * (G - ε₁ - mvpolyPolyDef_720 * δ) ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs (N.map R) (fun v => convexMeasureDef_462 (Function.invFun R v)) ξ := by
    rw [h_step_hyp_45016, ConvexMeasureNs1422.sum_mem_lem_910, hL]
    have := mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 val_fld_4140.le
    calc lam ^ 2 * (G - ε₁ - mvpolyPolyDef_720 * δ) = lam * (lam * (G - ε₁ - mvpolyPolyDef_720 * δ)) := by ring
      _ ≤ _ := this
  have hn : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - mvpolyPolyDef_720 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + mvpolyPolyDef_720 * δ) := by
    have h1 : norm_integral_eq_of_measurable_lem ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (CoreArithmeticNs3666.convex_measure_eq_zero_lem_728 _) h_le_hyp_4676 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - mvpolyPolyDef_720 * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + mvpolyPolyDef_720 * δ) := by
      rw [← hsG]; ring
    linarith
  have h_eq_hyp_7932 : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (convexMeasureDef_462 (Function.invFun R v)) ≤ t * η := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
    rw [hinv]
    exact hz u hu
  have key := card_le_lem_970 p (N.map R) (fun v => z (Function.invFun R v)) (fun v => convexMeasureDef_462 (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn h_eq_hyp_7932 hx
  rw [Cone.zmodDef_324, ← hR, convex_measure_eq_lem_6696]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * norm_integral_eq_of_measurable_lem ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.log_abs_sum_mem_lem_4]; ring]
    exact mul_le_mul_of_nonneg_left h_le_hyp_4676 (mul_nonneg val_fld_4140.le hη)
  have hb1 : mvpolyPolyDef_720 * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right h_coeff_eq_hyp_2 hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left h_step_hyp_40234 hε₀
  have h_mem_hyp_4052 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have h_step_hyp_38566 : η * s ≤ η * M := mul_le_mul_of_nonneg_left h_step_hyp_40234 hη
  have h_le_hyp_14844 : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have h_step_hyp_34224 : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have h_le_hyp_9744 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have h_step_hyp_47926 : 4 * ε₁ + 4 * (mvpolyPolyDef_720 * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left h_step_hyp_47926 (sq_nonneg lam)
  linarith

end AnalyticZeroFree
