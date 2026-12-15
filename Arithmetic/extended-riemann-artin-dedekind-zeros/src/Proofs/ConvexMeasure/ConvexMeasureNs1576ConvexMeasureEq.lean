module
public import Proofs.ConvexMeasure.ConvexMeasureNs1576ZmodNeZero
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1576

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}


theorem convex_measure_eq_lem_5788 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • convexMeasureDef_56 r n γ = primeZmodDef_50 r (t • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ) 0 := by
  funext i j μ
  simp only [convexMeasureDef_56, primeZmodDef_50, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem convex_measure_eq_lem_7038 (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • convexMeasureDef_56 r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ := by
  show t • ((r - (i : ℕ)) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem convex_measure_eq_of_measurable_lem_56 {J : Set ℝ} (matrix_eq_zero_lem_168 : MeasurableSet J) (t : ℝ≥0) :
    IsConvexMeasureEqPred56 n (t • convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [convex_measure_eq_lem_7038]; exact convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _

theorem convex_measure_eq_of_measurable_zmod_lem_4 {J : Set ℝ} (matrix_eq_zero_lem_168 : MeasurableSet J) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (t core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0) (w : Node2) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (t • convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
        (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * core_arithmetic_eq_of_matrix_lem_476 * r * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0)))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have h_card_hyp_30 : IsConvexMeasureEqPred56 n (fun _ : Fin (r + 1) =>
      (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _
  rw [← convex_measure_eq_lem_7518 S h_card_hyp_30 (fun _ => rfl) IsConvexMeasureExistsPred82 w, convex_measure_eq_lem_1360 S (convex_measure_eq_of_measurable_lem_56 matrix_eq_zero_lem_168 t) h_card_hyp_30 IsConvexMeasureExistsPred82]
  unfold primeSumPrimeDef
  simp only [convex_measure_eq_lem_7038, convex_measure_eq_lem_7354, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← sum_mem_lem_642 r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem convex_measure_eq_of_measurable_zmod_lem_8 {J : Set ℝ} (matrix_eq_zero_lem_168 : MeasurableSet J) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0) :
    tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
             (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
        (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 * primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0)))
        (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [AnalyticZeroFree.Cone.sum_eq_lem_664 S (fun _ => convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _) (fun _ => convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _) IsConvexMeasureExistsPred82]
  simp only [convex_measure_eq_lem_7354, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem convex_measure_eq_of_measurable_zmod_lem_10 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} {J : Set ℝ}
    (matrix_eq_zero_lem_168 : MeasurableSet J) (h_step_hyp_21432 : J ⊆ Set.Ici (2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) ∩ matrix_linear_eq_lem_80 p) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ zmodDef_308 p, ConvexMeasureConeNs2 Z' (y v))
    (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p (zmodDef_308 p) (fun x => IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) •
            convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 *
        primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0)))) +
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (zmodDef_308 p) y s) ^ 2 := by
  classical
  have h := convex_measure_eq_of_zmod_lem_270 S hW hn IsConvexMeasureExistsPred82 h_eq_hyp_5036 (zmodDef_308 p)
    (fun x => (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _) (fun _ => measurable_exists_lem) (zmodZmodDef_216 p) measurable_abs_zmod_eq_lem hy s
  have h_zmod_eq_hyp_14 : zmodDef_6 p (zmodDef_308 p) (fun x => IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) •
        convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) ⊞₂ y x) s =
      zmodDef_6 p (zmodDef_308 p) (fun v => IsAbsZmodPropPred8 S n (primeZmodDef_50 r ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p v)).toNNReal) •
        AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (zmodZmodDef_216 p v) ⊞₂ y v) s := by
    refine convex_measure_eq_lem_7684 (fun x hx => ?_) _
    rw [zmodZmodDef_216, if_pos hx, ← convex_measure_eq_lem_5788]
  rw [h_zmod_eq_hyp_14]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    log_le_of_measurable_lem (r := r) (n := n) hW hp matrix_eq_zero_lem_168 h_step_hyp_21432 (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem convex_measure_eq_zero_of_zmod_lem_14 {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
      (∀ a : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → ∀ k, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → IsConvexMeasureEqPred56 n b → ∀ k l, k ≠ l →
        tensorLiouvilleDef_126 (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => e (Z ω k))) (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : MatrixLinearNs1134 (Φ ∘ Z) := IsConvexMeasureExistsPred82.comp (convex_measure_eq_lem_4216 Φ)
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, h_step_hyp_7524⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun α ω => Φ (Z ω) α) hΦ
  have matrix_linear_exists_lem_288 : ∀ (a : AbsAbsStruct r) (k : Fin κ), AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => e (Z ω k)) =
      core_arithmetic_prop_lem_1546 Finset.univ fun i => AnalyticZeroFree.primeZmodDef_20 S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, h_step_hyp_57356, fun a ha k => ?_, fun a b ha hb k l artin_galois_exists_lem_838 => ?_⟩
  · rw [matrix_linear_exists_lem_288 a k]
    exact h_step_hyp_57356.core_arithmetic_mem_lem_430 fun i _ => hmem (k, i) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha i))
  · rw [matrix_linear_exists_lem_288 a k, matrix_linear_exists_lem_288 b l, h_step_hyp_57356.sum_mem_lem_946 (fun i _ => hmem (k, i) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha i)))
      (fun i _ => hmem (l, i) _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact h_step_hyp_7524 (k, i) (l, j) _ _ (fun h => artin_galois_exists_lem_838 (congrArg Prod.fst h)) (AnalyticZeroFree.Cone.abs_mem_lem_258 S (ha i))
      (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hb j))

theorem convex_measure_eq_zero_of_zmod_lem_8 {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z)
    (w : Node2) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧
      (∀ a : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → ∀ k, IsAbsZmodPropPred8 S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : AbsAbsStruct r, IsConvexMeasureEqPred56 n a → IsConvexMeasureEqPred56 n b → ∀ k l, k ≠ l →
        tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n a (fun ω => Z ω k) w) (IsAbsZmodPropPred8 S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, h_step_hyp_57356, hmem, h_step_hyp_7524⟩ := convex_measure_eq_zero_of_zmod_lem_14 S IsConvexMeasureExistsPred82 (Equiv.refl _)
    exact ⟨ℒ, h_step_hyp_57356, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l artin_galois_exists_lem_838 => h_step_hyp_7524 _ _ (fun i => ha _) (fun i => hb _) k l artin_galois_exists_lem_838⟩
  | some v =>
    let C := matrixDef_820 r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [poly_matrix_det_eq_lem]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, h_step_hyp_57356, hmem, h_step_hyp_7524⟩ := convex_measure_eq_zero_of_zmod_lem_14 S IsConvexMeasureExistsPred82 e
    exact ⟨ℒ, h_step_hyp_57356, fun a ha k => hmem a ha k, fun a b ha hb k l artin_galois_exists_lem_838 => h_step_hyp_7524 a b ha hb k l artin_galois_exists_lem_838⟩

end ArtinDedekindLSeries.ConvexMeasureNs1576
