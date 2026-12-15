module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart11
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureDvd
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618MatrixLinearLin
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure530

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
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : towerBound → ZMod (p ^ n)}

theorem convex_measure_prop_of_measurable_card_lem_30 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c) {r : ℝ≥0}
    (hr : (r : ℝ) ≤ hi) (hra : ∀ μ ∈ matrix_linear_eq_lem_80 p, r ≤ a (n - 1) μ) (h_step_hyp_41694 : ∀ μ ∈ U, c m μ + r ≤ a m μ) :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (artinGaloisDef_1432 U) +
        r * primeIntegralPrimeDef_2 p (artinGaloisDef_1432 U) * (1 - 3 * (N.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi)) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_20 S n N U m E₁ E₂) := by
  classical
  have h_finrank_le_hyp_46 := ConvexMeasureNs2132.ConvexMeasureNs2250.matrix_linear_prop_of_lin_indep_zmod_lem_2 hE hF
  have hL : MatrixLinearNs1134 L := MatrixLinearNs1134.computable_eq_lem_10 h_finrank_le_hyp_46
  have hL' : MatrixLinearNs1134 L' := MatrixLinearNs1134.snd h_finrank_le_hyp_46
  have hi : Indep L L' := MatrixLinearNs1134.mvpoly_poly_val_le_lem h_finrank_le_hyp_46
  have hβ := ConvexMeasureNs1234.abs_lt_lem_156 n r
  have ha' := ConvexMeasureNs1234.convex_measure_eq_lem_4932 ha r
  have hb := ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m + 1) (by omega)
  have he := ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := n) hW hU hUI (j := m) (by omega)
  have hint : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ ≤ IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i μ ∧
      IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) (i + 1) μ ≤ IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i μ := by
    intro i μ _
    simp only [IsPrimeZmodLtPred4]
    constructor <;> split_ifs <;> first | exact le_rfl | exact zero_le | omega
  have hA : primeZmodDef_20 S n a L = primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (fun _ : ℝ => r)) L ⊞₂ primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L := by
    rw [← convex_measure_eq_lem_6886 S hβ ha' hL]
    exact congrFun (convex_measure_eq_lem_4094 S fun i μ hμ => ConvexMeasureNs1234.convex_measure_mem_lem_254 ha hra i μ hμ) L
  have h_step_hyp_21172 : ConvexMeasureNs1910 n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have fx := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S hβ (E := L))
  have fx' := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S ha' (E := L))
  have h_eq_hyp_314 := (S.abs_prop_lem_10 hL).2 _ (abs_mem_lem_258 S ha (E := L))
  have polynomial_rings_eq_lem_7266 := (S.abs_prop_lem_10 hL').2 _ (abs_mem_lem_258 S h_step_hyp_21172 (E := L'))
  have h_eq_hyp_1952 := (S.abs_prop_lem_10 hL').2 _ (abs_mem_lem_258 S hc (E := L'))
  rw [hA] at h_eq_hyp_314
  have h_eq_hyp_7968 := (convex_measure_eq_lem_7626 hi fx.1 fx'.1 h_eq_hyp_314.1 fx.2 fx'.2 polynomial_rings_eq_lem_7266.2 h_eq_hyp_1952.2).2.2
  rw [artin_galois_eq_zero_lem_536 S hL', convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h_eq_hyp_7968
  have hsplit : primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L' = primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (fun _ : ℝ => r)) L ⊞₂
      (primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L ⊞₂ primeZmodDef_20 S n c L') := by
    rw [hA, h_eq_hyp_7968]
  have prod_prop_lem := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := zmodDef_20 S n N U m E₁ E₂) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
    (z := primeZmodDef_20 S n (IsPrimeZmodLtPred4 n (fun _ : ℝ => r)) L) (z' := primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L ⊞₂ primeZmodDef_20 S n c L')
  have h_eq_hyp_4536 := convex_measure_prop_of_measurable_card_lem_2 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF (r := fun _ : ℝ => r) measurable_const
    ⟨r, fun _ => le_rfl⟩ (t := r) hr (fun _ _ => le_rfl)
  have hgen := card_sum_le_of_measurable_lem_2 S hW hU hUI hm hk hE (primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L ⊞₂ primeZmodDef_20 S n c L')
  have h_le_hyp_1950 : 0 < N.card := by omega
  have val_fld_4070 : (0 : ℝ) < N.card := by exact_mod_cast h_le_hyp_1950
  have hsum : (N.card : ℝ) * (matrixMatrixDef_4 p n (ConvexMeasureNs1234.convexMeasureDef_530 n r a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) +
      ∑ i ∈ Finset.range n, primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (ConvexMeasureNs1234.convexMeasureDef_530 n r a i ⊓ c i))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U) i - IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U) i))) ≤
      ∑ w ∈ N, tensorLiouvilleDef_126 (primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L ⊞₂ primeZmodDef_20 S n c L')
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w) := by
    have h := Finset.card_nsmul_le_sum N (fun w => tensorLiouvilleDef_126 (primeZmodDef_20 S n (ConvexMeasureNs1234.convexMeasureDef_530 n r a) L ⊞₂ primeZmodDef_20 S n c L')
        (zmodDef_164 S n (IsPrimeZmodLtPred4 (m + 1) (artinGaloisDef_1432 U)) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) E₁ E₂ w)) _
      (fun w _ => sum_le_of_zmod_lem_34 S ha' hc hb he hint hE hF w)
    rw [nsmul_eq_mul] at h
    exact h
  have h_step_hyp_46490 := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr val_fld_4070).le
  rw [← mul_assoc, inv_mul_cancel₀ val_fld_4070.ne', one_mul] at h_step_hyp_46490
  have h_step_hyp_27402 := ConvexMeasureNs1234.sum_mem_of_measurable_lem hW hU hUI ha hc hm hra h_step_hyp_41694
  rw [hsplit]
  linarith [prod_prop_lem, h_eq_hyp_4536, hgen, h_step_hyp_46490, h_step_hyp_27402]


theorem convex_measure_prop_of_measurable_card_lem_10 (hW : IsConvexMeasureIffPred8) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) {lo hi : ℝ} (hlo : 0 < lo)
    (h_subset_hyp_240 : U ⊆ Set.Icc lo hi) {m : ℕ} (hm : m < n) (hk : 3 ≤ N.card) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    {v : OnePoint (ZMod p)} (core_arithmetic_eq_lem_15176 : v ∉ N) {L L' : towerBound → ZMod (p ^ n)} (hF : ConvexMeasureNs2250 E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (hc : ConvexMeasureNs1910 n c)
    (hac : ∀ i, ∀ μ ∈ matrix_linear_eq_lem_80 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (h_le_hyp_3642 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ) :
    matrixMatrixDef_4 p n (a + c) (IsPrimeZmodLtPred4 m (artinGaloisDef_1432 U)) + primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (c m)) (artinGaloisDef_1432 U) +
        θ * primeIntegralPrimeDef p (artinGaloisDef_1432 U) (artinGaloisDef_1432 U) * (1 - (2 * n + 2) * (N.card : ℝ)⁻¹) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (primeZmodDef_20 S n a L ⊞₂ primeZmodDef_20 S n c L') (zmodDef_20 S n N U m E₁ E₂) := by
  rw [ConvexMeasureNs1234.convex_measure_eq_of_measurable_lem_148 hW hU hUI ha hc hm]
  exact convex_measure_prop_of_measurable_card_lem_28 S hW hU hUI hlo h_subset_hyp_240 hm hk hE core_arithmetic_eq_lem_15176 hF ha hc hac hθ h_le_hyp_3642


end AnalyticZeroFree.Cone.ConvexMeasureNs794
