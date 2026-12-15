module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists
public import Proofs.ConvexMeasure.ConvexMeasureNs940SumLeInj
public import Proofs.ConvexMeasure.ConvexMeasureNs1368ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1690MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1904ConvexMeasureEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem convex_measure_le_lem_568 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ E : Finset (Fin κ → Fin (m + 1) → ℤ),
      (∑ v, polynomial_rings_exists_lem_10 v * ∑ i : Fin m,
          PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
            fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
              wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) ≤
        m * PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) +
          κ * (ArtinGaloisNs2082 m : ℝ) * artinGaloisDef_1432 + m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4)) →
    (∀ y ∈ E, ∀ k l, |((y k l : ℤ) : ℝ)| ≤ Real.exp (Θ ^ 2)) →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N, MatrixLinearNs1134 X → ∀ B : WittSubspaceNs122, B.Is X →
      -tensorLiouvilleDef_126 ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X) (WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B) ≤
        5 * m * H X + 5 * κ * (ArtinGaloisNs2082 m : ℝ) * artinGaloisDef_1432 +
          15 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) + ConvexMeasureNs1482.tendstoDef sc 5 := by
  obtain ⟨C, c, h_eq_hyp_7540⟩ := ConvexMeasureNs1690.convex_measure_prop_of_exp_abs_lem_2
  refine ⟨C, c, ?_⟩
  intro w sc g h_le_hyp_8786 ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS E hreg hE R hR₁ hR₂ X hX B hB
  set matrix_linear_le_lem_1332 := WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 B with hnB
  have core_arithmetic_le_lem_1142 : matrix_linear_le_lem_1332.integrable_integral_eq_of_tendsto_lem = 0 := ConvexMeasureNs1368.convex_measure_eq_zero_lem_300 (w := w) B
  have hϖ : (0 : ℝ) < ϖ := by
    rw [hS.val_fld_4342]
    exact mul_pos (by norm_num) (mul_pos g.val_fld_5168 (Real.exp_pos _))
  have h_irred_hyp : (0 : ℝ≥0) < ϖ := by exact_mod_cast hϖ
  have matrix_linear_exists_lem_288 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  set submoduleDef_176 : Fin 3 → ConvexMeasureNs1988 w (MatrixLinearNs2330 (convexMeasureDef_156 E) N) := fun i =>
    ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N)) with h_eq_hyp_7932
  set h_eq_hyp_2052 := tensorLiouvilleDef_126 ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R submoduleDef_176).Y X) matrix_linear_le_lem_1332 with h_step_hyp_20768
  have hA : ((3 : ℝ) * ϖ)⁻¹ * ∑ i, tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 i).Y X)) matrix_linear_le_lem_1332 ≤ h_eq_hyp_2052 := by
    have h := ConvexMeasureNs940.sum_le_of_inj_lem_10 inj_eq_lem_582 matrix_linear_exists_lem_288 h_irred_hyp R submoduleDef_176 X matrix_linear_le_lem_1332 core_arithmetic_le_lem_1142
    have e : ((Nat.succ 2 : ℕ) : ℝ) = 3 := by norm_num
    rw [e] at h
    exact h
  have h_le_hyp_6318 : tensorLiouvilleDef_126 ((MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X) matrix_linear_le_lem_1332 = 3 * h_eq_hyp_2052 := by
    have e : (MatrixLinearNs2814 (w := w) (convexMeasureDef_156 E) N ϖ R).Y X = (3 : ℝ≥0) • (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R submoduleDef_176).Y X := rfl
    rw [e, convex_measure_eq_lem_1146, h_step_hyp_20768]
    norm_num
  have val_fld_5684 : ∀ i : Fin 3, (ϖ : ℝ) * ((mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * tensorLiouvilleDef_126 ((convexMeasureDef_10 (w := w) m (injAbsDef_2 i)
      (convexMeasureDef_790 (convexMeasureDef_156 E) N)).Y X) matrix_linear_le_lem_1332) - ϖ * (m + ConvexMeasureNs1482.tendstoDef sc 5 / 3) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 i).Y X)) matrix_linear_le_lem_1332 := by
    intro i
    have h := h_eq_hyp_7540 w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS E hE R hR₁ hR₂ X hX B hB i
    have e : tensorLiouvilleDef_126 ((ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N))).Y X) matrix_linear_le_lem_1332 =
        (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) * tensorLiouvilleDef_126 ((convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N)).Y X) matrix_linear_le_lem_1332 :=
      convex_measure_eq_lem_1146 _ _ _
    rw [e] at h
    exact h
  have h_eq_hyp_4292 : ∀ (i : Fin 3) (v : Fin 3), injAbsDef_2 i = polynomial_rings_dvd_of_mvpoly_poly_lem v →
      tensorLiouvilleDef_126 ((convexMeasureDef_10 (w := w) m (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N)).Y X) matrix_linear_le_lem_1332 =
        -∑ j : Fin m, PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
          fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
            wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) := by
    intro i v hiv
    rw [ConvexMeasureNs1368.convex_measure_prop_lem_548 (injAbsDef_2 i) (convexMeasureDef_790 (convexMeasureDef_156 E) N) X hX B hB, Finset.sum_range, hiv]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ConvexMeasureNs1904.zmod_eq_lem_746 E X hX v j
  set S : Fin 3 → ℝ := fun v => ∑ j : Fin m, PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
      fun (k : Fin κ) (l : Fin ((j : ℕ) + 1)) =>
        wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ j.2.le) l)) with h_step_hyp_43226
  have core_arithmetic_eq_zero_lem_46 := h_eq_hyp_4292 0 2 rfl
  have hf1 := h_eq_hyp_4292 1 1 rfl
  have hf2 := h_eq_hyp_4292 2 0 rfl
  have hc0 : ((mvpolyPolyDef_574 (injAbsDef_2 0) : ℝ≥0) : ℝ) = 4 := by simp [mvpolyPolyDef_574, injAbsDef_2]
  have hc1 : ((mvpolyPolyDef_574 (injAbsDef_2 1) : ℝ≥0) : ℝ) = 3 := by simp [mvpolyPolyDef_574, injAbsDef_2]
  have norm_le_lem_26 : ((mvpolyPolyDef_574 (injAbsDef_2 2) : ℝ≥0) : ℝ) = 3 := by simp [mvpolyPolyDef_574, injAbsDef_2]
  have h_ne_zero_hyp_608 := val_fld_5684 0
  have val_fld_1682 := val_fld_5684 1
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 := val_fld_5684 2
  rw [hc0, core_arithmetic_eq_zero_lem_46] at h_ne_zero_hyp_608
  rw [hc1, hf1] at val_fld_1682
  rw [norm_le_lem_26, hf2] at polynomial_rings_mem_of_mvpoly_poly_lem_170
  rw [Fin.sum_univ_three] at hA
  have h_le_hyp_2918 : polynomial_rings_exists_lem_10 0 = 3 / 5 := by simp [polynomial_rings_exists_lem_10, A]; norm_num
  have h_step_hyp_37720 : polynomial_rings_exists_lem_10 1 = 3 / 5 := by simp [polynomial_rings_exists_lem_10, A]; norm_num
  have h_step_hyp_41660 : polynomial_rings_exists_lem_10 2 = 4 / 5 := by simp [polynomial_rings_exists_lem_10, A]; norm_num
  rw [Fin.sum_univ_three, h_le_hyp_2918, h_step_hyp_37720, h_step_hyp_41660, ← ConvexMeasureNs1904.zmod_eq_lem_612 E X hX] at hreg
  set Q : ℝ := 4 * S 2 + 3 * S 1 + 3 * S 0 with hQ
  have hsum : (ϖ : ℝ) * (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5)) ≤
      tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 0).Y X)) matrix_linear_le_lem_1332 + tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 1).Y X)) matrix_linear_le_lem_1332 +
        tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 2).Y X)) matrix_linear_le_lem_1332 := by
    have e : (ϖ : ℝ) * (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5)) =
        ((ϖ : ℝ) * (4 * -S 2) - ϖ * (m + ConvexMeasureNs1482.tendstoDef sc 5 / 3)) + ((ϖ : ℝ) * (3 * -S 1) - ϖ * (m + ConvexMeasureNs1482.tendstoDef sc 5 / 3)) +
          ((ϖ : ℝ) * (3 * -S 0) - ϖ * (m + ConvexMeasureNs1482.tendstoDef sc 5 / 3)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have hC : (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5)) / 3 ≤ h_eq_hyp_2052 := by
    have e : (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5)) / 3 = ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5))) := by
      field_simp
    rw [e]
    calc ((3 : ℝ) * ϖ)⁻¹ * ((ϖ : ℝ) * (-Q - (3 * m + ConvexMeasureNs1482.tendstoDef sc 5)))
        ≤ ((3 : ℝ) * ϖ)⁻¹ * (tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 0).Y X)) matrix_linear_le_lem_1332 + tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 1).Y X)) matrix_linear_le_lem_1332 +
          tensorLiouvilleDef_126 (ConvexMeasureNs2026.convex_measure_eq_lem_3002 R (ϖ • (submoduleDef_176 2).Y X)) matrix_linear_le_lem_1332) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ h_eq_hyp_2052 := hA
  have hL : 0 ≤ Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) := by
    have h := Real.log_natCast_nonneg (4 * ((m + 1) * κ))
    push_cast at h ⊢
    exact h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h3 : (3 : ℝ) * m ≤ 10 * m * (Real.log (4 * (((m + 1) * κ : ℕ) : ℝ)) + 4) := by nlinarith
  rw [h_le_hyp_6318]
  linarith

end ArtinDedekindLSeries.Filter
