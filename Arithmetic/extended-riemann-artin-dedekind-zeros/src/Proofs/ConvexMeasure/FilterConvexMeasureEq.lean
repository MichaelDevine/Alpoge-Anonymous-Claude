module
public import Proofs.CoreArithmetic.FilterZmod308
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1576ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.CombinatoricsGraph.FilterFieldAbsSumLe
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2
public import Proofs.MatrixLinear.ConvexMeasureFrameNsProductsZmodMem34Part2
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs1576

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}

theorem convex_measure_eq_of_measurable_zmod_lem_14 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} {J : Set ℝ}
    (matrix_eq_zero_lem_168 : MeasurableSet J) (h_step_hyp_21432 : J ⊆ Set.Ici (2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) ∩ matrix_linear_eq_lem_80 p) :
    dist (zmodDef_6 p (zmodDef_308 p) (fun x => IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) •
        convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
      (AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
        (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) Z) ^ 2 ≤
      (r + 1) * r ^ 2 * n * Real.log p := by
  classical
  set I : ℝ := primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0)))
    (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set z : OnePoint (ZMod p) → W.M.F := fun x => IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) •
    convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) with hz
  set X := AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
    (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) Z with hX
  set s := Node2.IsSubmoduleIffPred p (some 0)
  have h1 := convex_measure_eq_of_measurable_zmod_lem_10 S hW hn hp IsConvexMeasureExistsPred82 matrix_eq_zero_lem_168 h_step_hyp_21432 (Z' := fun _ : towerBound => ()) (ConvexMeasureNs72.convex_measure_eq_lem_6748 IsConvexMeasureExistsPred82.1)
    (y := fun _ => 0) (fun _ _ => Chain2.zmod_eventually_lem_12 _) s
  simp only [CoreArithmeticNs3666.convex_measure_eq_lem_2852, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, CoreArithmeticNs3666.convex_measure_iff_lem_362] at h1
  have h3 : n * core_arithmetic_eq_of_matrix_lem_476 ^ 2 * r * I * 2 * (r * (r + 1) / 2) ≤ tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) z s) X := by
    refine le_trans (le_of_eq ?_) (sum_eq_zero_lem_144 (zmodDef_308 p) z s X)
    rw [Finset.sum_congr rfl fun x _ => convex_measure_eq_of_measurable_zmod_lem_4 S matrix_eq_zero_lem_168 IsConvexMeasureExistsPred82 _ core_arithmetic_eq_of_matrix_lem_476 _,
      sum_mem_lem_2020 (fun k => (n : ℝ) * ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 k).toNNReal : ℝ≥0) : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * r * I * (r * (r + 1) / 2))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (log_sum_le_lem_158.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, log_sum_le_lem_158.2]
    ring
  rw [CoreArithmeticNs3666.abs_le_lem_16, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 X, hX, convex_measure_eq_of_measurable_zmod_lem_8 S matrix_eq_zero_lem_168 IsConvexMeasureExistsPred82 core_arithmetic_eq_of_matrix_lem_476]
  push_cast at h1 h3 ⊢
  nlinarith

private theorem sum_eq_lem_1390 {κ : ℕ} (f : Fin κ → Fin κ → ℝ) (hf : ∀ k l, k ≠ l → f k l = 0) :
    ∑ k, ∑ l, f k l = ∑ k, f k k :=
  Finset.sum_congr rfl fun k _ =>
    Finset.sum_eq_single k (fun l _ hl => hf k l (Ne.symm hl)) (by simp)

theorem convex_measure_eq_of_measurable_zmod_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (hp : 7 ≤ p) (hrp : r < p)
    {κ : ℕ} {Z : towerBound → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {core_arithmetic_eq_of_matrix_lem_476 : ℝ≥0} {J : Set ℝ}
    (matrix_eq_zero_lem_168 : MeasurableSet J) (h_step_hyp_21432 : J ⊆ Set.Ici (2 * (core_arithmetic_eq_of_matrix_lem_476 : ℝ)) ∩ matrix_linear_eq_lem_80 p) :
    dist (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ =>
        IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0)))
          (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) (Node2.IsSubmoduleIffPred p (some 0)))
      (core_arithmetic_prop_lem_1546 Finset.univ fun k : Fin κ => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) =>
        (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0))) fun ω => Z ω k) ^ 2 ≤
      κ * ((r + 1) * r ^ 2 * n * Real.log p) := by
  classical
  set I : ℝ := primeIntegralPrimeDef p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0)))
    (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (J.indicator fun _ => (1 : ℝ≥0))) with hI
  set c : AbsAbsStruct r := fun _ => (core_arithmetic_eq_of_matrix_lem_476 * r) • AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 n (J.indicator fun _ => (1 : ℝ≥0)) with hc
  have h_card_hyp_30 : IsConvexMeasureEqPred56 n c := fun _ => convex_measure_eq_of_measurable_lem_146 matrix_eq_zero_lem_168 _
  have h_lt_hyp_1880 : ∀ k, MatrixLinearNs1134 fun ω => Z ω k := fun k => ((convex_measure_iff_lem_316 (E := fun k ω => Z ω k)).1 IsConvexMeasureExistsPred82).1 k
  set L : Fin κ → OnePoint (ZMod p) → W.M.F := fun k x =>
    IsAbsZmodPropPred8 S n ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal) • convexMeasureDef_56 r n (J.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) with hL
  set h_eq_hyp_9606 : Fin κ → W.M.F := fun k => AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n c fun ω => Z ω k with h_step_hyp_7792
  set s0 := Node2.IsSubmoduleIffPred p (some 0)
  choose ℒ h_step_hyp_57356 hmem h_step_hyp_7524 using fun w => convex_measure_eq_zero_of_zmod_lem_8 S IsConvexMeasureExistsPred82 w
  have h_step_hyp_11428 : ∀ k w, h_eq_hyp_9606 k = IsAbsZmodPropPred8 S n c (fun ω => Z ω k) w := fun k w =>
    (convex_measure_eq_lem_7518 S h_card_hyp_30 (fun _ => rfl) (h_lt_hyp_1880 k) w).symm
  have h_mem_hyp_1512 : ∀ k x, L k x ∈ ℒ (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x)) := fun k x => hmem _ _ (convex_measure_eq_of_measurable_lem_56 matrix_eq_zero_lem_168 _) k
  have h_mem_hyp_390 : ∀ k w, h_eq_hyp_9606 k ∈ ℒ w := fun k w => by rw [h_step_hyp_11428 k w]; exact hmem w c h_card_hyp_30 k
  set B : ℝ := n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 * I) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ I := by
      rw [hI, ← integral_eq_lem_184]
      exact setIntegral_nonneg AnalyticZeroFree.Cone.measurable_eq_lem_68 fun μ _ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    positivity
  have hnorm : ∀ t : Finset (Fin κ),
      norm_integral_eq_of_measurable_lem (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 t fun k => L k x) s0) ^ 2 ≤ t.card * B := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simp only [convex_measure_eq_zero_lem_830, ConvexMeasureFrameNs.matrix_linear_eq_zero_lem_1662, CoreArithmeticNs3666.convex_measure_iff_lem_362, Finset.card_empty]
      simp
    · intro a t ha ih
      have hsplit : (fun x => core_arithmetic_prop_lem_1546 (insert a t) fun k => L k x) =
          fun x => L a x ⊞₂ core_arithmetic_prop_lem_1546 t fun k => L k x := by
        funext x
        exact convex_measure_eq_lem_5106 (h_step_hyp_57356 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))) ha fun k _ => h_mem_hyp_1512 k x
      have hind : Indep (fun ω => Z ω a) fun ω (k : t) => Z ω k :=
        MatrixLinearNs1134.convex_measure_eq_lem_4506 (E := fun k ω => Z ω k) IsConvexMeasureExistsPred82 (i := Subtype.val) fun k h => ha (h ▸ k.2)
      have hfix : ∀ v ∈ zmodDef_308 p, ConvexMeasureConeNs2 (fun ω (k : t) => Z ω k) (core_arithmetic_prop_lem_1546 t fun k => L k v) := by
        intro v _ g hg
        rw [abs_eq_lem_178]
        refine convex_measure_eq_lem_5068 fun k hk => ?_
        refine ConvexMeasureConeNs2.mono (abs_eq_lem_228 S (convex_measure_eq_of_measurable_lem_56 matrix_eq_zero_lem_168 _) (h_lt_hyp_1880 k) _) (fun ω ω' h => ?_) g hg
        exact congrFun h ⟨k, hk⟩
      have h := convex_measure_eq_of_measurable_zmod_lem_10 S hW hn hp (h_lt_hyp_1880 a) matrix_eq_zero_lem_168 h_step_hyp_21432 hind hfix s0
      rw [hsplit, Finset.card_insert_of_notMem ha]
      calc norm_integral_eq_of_measurable_lem (zmodDef_6 p (zmodDef_308 p) (fun x => L a x ⊞₂ core_arithmetic_prop_lem_1546 t fun k => L k x) s0) ^ 2
          ≤ B + norm_integral_eq_of_measurable_lem (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 t fun k => L k x) s0) ^ 2 := h
        _ ≤ ((t.card + 1 : ℕ) : ℝ) * B := by push_cast; nlinarith [ih]
  have hX2 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ h_eq_hyp_9606) (core_arithmetic_prop_lem_1546 Finset.univ h_eq_hyp_9606) =
      κ * ((r + 1) * (n * (((r : ℝ) * core_arithmetic_eq_of_matrix_lem_476) ^ 2 * I))) := by
    rw [(h_step_hyp_57356 (polynomial_rings_dvd_of_mvpoly_poly_lem 0)).sum_mem_lem_946 (fun k _ => h_mem_hyp_390 k _) (fun k _ => h_mem_hyp_390 k _),
      sum_eq_lem_1390 _ fun k l artin_galois_exists_lem_838 => by rw [h_step_hyp_11428 k (polynomial_rings_dvd_of_mvpoly_poly_lem 0), h_step_hyp_11428 l (polynomial_rings_dvd_of_mvpoly_poly_lem 0)]; exact h_step_hyp_7524 _ c c h_card_hyp_30 h_card_hyp_30 k l artin_galois_exists_lem_838]
    simp only [h_step_hyp_7792, hc, convex_measure_eq_of_measurable_zmod_lem_8 S matrix_eq_zero_lem_168 (h_lt_hyp_1880 _) core_arithmetic_eq_of_matrix_lem_476, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h_eq_hyp_7716 : ∀ x, tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ fun k => L k x) (core_arithmetic_prop_lem_1546 Finset.univ h_eq_hyp_9606) =
      κ * (n * (core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 (zmodDef_330 p x)).toNNReal : ℝ≥0) * core_arithmetic_eq_of_matrix_lem_476 * r * I * (r * (r + 1) / 2)) := fun x => by
    rw [(h_step_hyp_57356 (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))).sum_mem_lem_946 (fun k _ => h_mem_hyp_1512 k x) (fun k _ => h_mem_hyp_390 k _),
      sum_eq_lem_1390 _ fun k l artin_galois_exists_lem_838 => by
        rw [h_step_hyp_11428 l (polynomial_rings_dvd_of_mvpoly_poly_lem (zmodDef_330 p x))]; exact h_step_hyp_7524 _ _ c (convex_measure_eq_of_measurable_lem_56 matrix_eq_zero_lem_168 _) h_card_hyp_30 k l artin_galois_exists_lem_838]
    simp only [hL, h_step_hyp_7792, hc, convex_measure_eq_of_measurable_zmod_lem_4 S matrix_eq_zero_lem_168 (h_lt_hyp_1880 _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hI]
  have h3 : κ * (n * core_arithmetic_eq_of_matrix_lem_476 ^ 2 * r * I * 2 * (r * (r + 1) / 2)) ≤
      tensorLiouvilleDef_126 (zmodDef_6 p (zmodDef_308 p) (fun x => core_arithmetic_prop_lem_1546 Finset.univ fun k => L k x) s0) (core_arithmetic_prop_lem_1546 Finset.univ h_eq_hyp_9606) := by
    refine le_trans (le_of_eq ?_) (sum_eq_zero_lem_144 (zmodDef_308 p) _ s0 _)
    rw [Finset.sum_congr rfl fun x _ => h_eq_hyp_7716 x, sum_mem_lem_2020 (fun k => (κ : ℝ) *
      (n * ((core_arithmetic_eq_of_matrix_lem_476 * (polynomial_rings_exists_lem_10 k).toNNReal : ℝ≥0) : ℝ) * core_arithmetic_eq_of_matrix_lem_476 * r * I * (r * (r + 1) / 2)))]
    simp only [NNReal.coe_mul, fun k => Real.coe_toNNReal _ (log_sum_le_lem_158.1 k).1]
    simp only [mul_assoc, ← Finset.mul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, log_sum_le_lem_158.2]
    ring
  have h1 := hnorm Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h1
  rw [CoreArithmeticNs3666.abs_le_lem_16, ← CoreArithmeticNs3666.convex_measure_eq_zero_lem_266 (core_arithmetic_prop_lem_1546 Finset.univ h_eq_hyp_9606), hX2]
  push_cast at h1 h3 ⊢
  nlinarith

end ArtinDedekindLSeries.Filter
