module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNe
public import Proofs.ConvexMeasure.MatrixLinearNs370CurveReductionPart2
public import Proofs.WittSubspace.WittSubspaceNs408AbstractWittSubspace1002
public import Proofs.ConvexMeasure.ConvexMeasureNs1882ConvexMeasureEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem artin_galois_prop_lem_2748 {C : ℝ≥0} (val_fld_5594 : C ≠ 0) {x y : M.F} {e : ConvexMeasureLatticeNs (M.Sub Unit)} {c : ℝ}
    (h : PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs x (e • C⁻¹ • y) c) : PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs (C • x) (e • y) (C * c) := by
  have hC' : (C : ℝ) ≠ 0 := by exact_mod_cast val_fld_5594
  have h_step_hyp_44032 : C⁻¹ ≠ 0 := inv_ne_zero val_fld_5594
  unfold PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs at h ⊢
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := h.1 (a / C)
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_5594, ConvexMeasureLatticeNs.convex_measure_eq_lem_7182]
    rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_7182, FilteredRingGrading.convex_measure_eq_lem_7182 h_step_hyp_44032] at h1
    have e1 : (a / C - c) / ((C⁻¹ : ℝ≥0) : ℝ) = a - C * c := by
      rw [NNReal.coe_inv]; field_simp
    rwa [e1] at h1
  · have h2 := h.2 (a / C)
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 val_fld_5594, ConvexMeasureLatticeNs.convex_measure_eq_lem_7182]
    rw [ConvexMeasureLatticeNs.convex_measure_eq_lem_7182, FilteredRingGrading.convex_measure_eq_lem_7182 h_step_hyp_44032] at h2
    have e2 : a / C / ((C⁻¹ : ℝ≥0) : ℝ) = a := by rw [NNReal.coe_inv]; field_simp
    have matrix_linear_eq_lem_9940 : (a - C * c) / C = a / C - c := by field_simp
    rw [e2] at h2
    rw [matrix_linear_eq_lem_9940]
    exact h2

theorem artin_galois_eq_lem_8056 (D : ℕ) (s : (AlgClosureLoc6 p)ˣ) :
    ((ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s : (AlgClosureLoc6 p)ˣ) : AlgClosureLoc6 p) ^ p ^ D = s := by
  have h := (iterateFrobeniusEquiv (AlgClosureLoc6 p) p D).apply_symm_apply (s : AlgClosureLoc6 p)
  rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at h
  exact h

theorem artin_galois_prop_lem_1134 {w : M.F} (hn : norm_integral_eq_of_measurable_lem (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)) = norm_integral_eq_of_measurable_lem w)
    (mvpoly_poly_ideal_exists_lem_42 : tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ N.up) (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)) = tensorLiouvilleDef_126 N.up w)
    (hdn : tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ N.deriv_norm_integral_le_lem_2) (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)) = tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 w) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)) = -tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 w ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)) = -tensorLiouvilleDef_126 N.up w ∧
      (submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)).matrix_linear_le_lem_12 ≤ -tensorLiouvilleDef_126 N.up w - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 w := by
  set h := submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2) with hh
  have H := convex_measure_eq_lem_3984 p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2)
  rw [← hh] at H
  have matrix_linear_le_lem_662 : ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ≠ ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) := by simp
  have h_coeff_eq_zero_hyp_8 : ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_integrable_hyp_120 : ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have h_eq_hyp_3362 : N.up ⊞₂ N.deriv_norm_integral_le_lem_2 = 0 := N.matrix_linear_eq_lem_3368
  have h_step_hyp_928 : N.deriv_norm_integral_le_lem_2 ⊞₂ N.up = 0 := N.matrix_linear_eq_lem_3368.symm
  have u0 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := h) (s := ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (z := N.up) (z' := N.deriv_norm_integral_le_lem_2)
  rw [h_eq_hyp_3362, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, hdn] at u0
  have tensor_liouville_eq_lem_620 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := h) (s := OnePoint.infty) (z := N.deriv_norm_integral_le_lem_2) (z' := N.up)
  rw [h_step_hyp_928, ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, mvpoly_poly_ideal_exists_lem_42] at tensor_liouville_eq_lem_620
  have convexMeasureDef_642 := convex_measure_le_lem_668 p h_coeff_eq_zero_hyp_8 N.up 0 H.fin
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, convex_measure_eq_lem_2852, convex_measure_eq_lem_500, mvpoly_poly_ideal_exists_lem_42] at convexMeasureDef_642
  have li := convex_measure_le_lem_668 p h_coeff_eq_zero_hyp_8 0 N.deriv_norm_integral_le_lem_2 H.fin
  rw [ConvexMeasureNs1422.convex_measure_eq_zero_lem_968, convex_measure_eq_lem_2438, convex_measure_eq_lem_500, hdn] at li
  have c1 := ConvexMeasureNs1422.convex_measure_le_lem_3826 (ξ := h) (s := ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))) (z := w)
  have c2 := (le_abs_self _).trans (abs_le_lem_606 w (h.convex_measure_eq_lem_120 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))))
  rw [ConvexMeasureNs1422.convex_measure_eq_lem_4080, hn] at c2
  have hE := H.eq
  have hsum : ConvexMeasureNs1422.PolynomialRingsLemmasNs (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up w N.deriv_norm_integral_le_lem_2) h =
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up h + ConvexMeasureNs1422.convex_measure_le_lem_46 ((1 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) w h +
        ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 h - h.matrix_linear_le_lem_12 := by
    classical
    unfold ConvexMeasureNs1422.PolynomialRingsLemmasNs PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168
    rw [Finset.sum_insert (by simp [matrix_linear_le_lem_662, h_coeff_eq_zero_hyp_8]), Finset.sum_insert (by simp [h_integrable_hyp_120]), Finset.sum_singleton]
    simp [PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210, matrix_linear_le_lem_662.symm, h_coeff_eq_zero_hyp_8.symm, h_integrable_hyp_120.symm]
    ring
  rw [hsum, hn] at hE
  have hsq : norm_integral_eq_of_measurable_lem w ^ 2 = norm_integral_eq_of_measurable_lem w * norm_integral_eq_of_measurable_lem w := sq _
  refine ⟨by linarith, by linarith, by linarith⟩

theorem artin_galois_exists_lem_90 (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) (h_le_hyp_1094 : N.up.integrable_integral_eq_of_tendsto_lem = 0)
    (h_tot_deg_le_hyp_6 : N.deriv_norm_integral_le_lem_2.integrable_integral_eq_of_tendsto_lem = 0) {y : M.F} {A : ℝ} (htop : ∀ a, a < -A → y.step a = ⊤)
    (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ} (hfp : ∀ D, D₀ ≤ D → N.WittSubspaceNs26 p D c y) :
    ∃ ξ : CurveReduction p M, ξ.ConvexMeasureNs310 ∧
      (∃ K : ℝ, ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → ∀ D : ℕ,
        PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs (ξ.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
          (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • y) (K / (p : ℝ) ^ D)) ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)) N.up ξ = -tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y ∧
      ConvexMeasureNs1422.convex_measure_le_lem_46 OnePoint.infty N.deriv_norm_integral_le_lem_2 ξ = -tensorLiouvilleDef_126 N.up y ∧
      ξ.matrix_linear_le_lem_12 ≤ -tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y := by
  obtain ⟨C, h_lt_hyp_366, h_step_hyp_47996⟩ := convex_measure_ne_lem_4 matrix_linear_eq_zero_lem_912 htop hbot hfp
  have val_fld_5594 : C ≠ 0 := h_lt_hyp_366.ne'
  have h_mem_hyp_258 : (C : ℝ) ≠ 0 := by exact_mod_cast val_fld_5594
  set h := submoduleDef p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2) with hh
  have h_step_hyp_26934 : ∀ s : OnePoint (AlgClosureLoc6 p), h.convex_measure_eq_lem_120 s = IsConvexMeasureEqZeroPred22 N (C⁻¹ • y) s := fun s =>
    convex_measure_eq_lem_6696 p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2) s
  have h_eq_hyp_2362 : ∀ s : (AlgClosureLoc6 p)ˣ, (s : AlgClosureLoc6 p) ≠ 1 → ∀ D : ℕ,
      PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs (h.convex_measure_eq_lem_120 ((s : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p)))
        (convexMeasureDef_274 (N.tor p D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s))⁻¹ • C⁻¹ • y) (3 / (p : ℝ) ^ D) := by
    intro s hs D
    have h1 := h_step_hyp_47996 D (ArtinDedekindLSeries.WittSubspaceNs408.wittSubspaceDef_788 D s) (by rw [artin_galois_eq_lem_8056]; exact hs)
    rw [artin_galois_eq_lem_8056] at h1
    rw [h_step_hyp_26934]
    exact h1
  obtain ⟨hn, mvpoly_poly_ideal_exists_lem_42, hdn⟩ := ConvexMeasureNs1882.prod_iff_lem_2 matrix_linear_eq_zero_lem_912 h_le_hyp_1094 h_tot_deg_le_hyp_6 htop hbot h_lt_hyp_366 h_eq_hyp_2362
  obtain ⟨linear_recurrence_eq_lem_476, matrix_linear_eq_lem_7212, det_le_lem_16⟩ := artin_galois_prop_lem_1134 hn mvpoly_poly_ideal_exists_lem_42 hdn
  have H := convex_measure_eq_lem_3984 p (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_168 p) (PlacedTensorLiouville.MatrixLinearNs1650.primeDef_210 N.up (C⁻¹ • y) N.deriv_norm_integral_le_lem_2)
  rw [← hh] at H
  have hiu : tensorLiouvilleDef_126 N.up (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * tensorLiouvilleDef_126 N.up y := convex_measure_eq_lem_5064 _ _ _
  have coreArithmeticDef_2274 : tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 (C⁻¹ • y) = (C⁻¹ : ℝ≥0) * tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y := convex_measure_eq_lem_5064 _ _ _
  rw [NNReal.coe_inv] at hiu coreArithmeticDef_2274
  refine ⟨C • h, H.fin.smul C, ⟨3 * C, fun s hs D => ?_⟩, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs1422.convex_measure_le_lem_1786]
    have h2 := artin_galois_prop_lem_2748 val_fld_5594 (h_eq_hyp_2362 s hs D)
    have e : (3 * (C : ℝ)) / (p : ℝ) ^ D = C * (3 / (p : ℝ) ^ D) := by ring
    rw [e]
    exact h2
  · rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, linear_recurrence_eq_lem_476, coreArithmeticDef_2274]
    field_simp
  · rw [ConvexMeasureNs1422.convex_measure_lt_lem_58, matrix_linear_eq_lem_7212, hiu]
    field_simp
  · have matrix_linear_eq_lem_5466 : (C • h).matrix_linear_le_lem_12 = C * h.matrix_linear_le_lem_12 := by
      unfold ConvexMeasureNs1422.matrix_linear_le_lem_12
      rw [ConvexMeasureNs1422.sum_eq_lem_966, ENNReal.toReal_mul, ENNReal.coe_toReal]
    rw [matrix_linear_eq_lem_5466]
    have val_fld_5610 : (0 : ℝ) ≤ C := C.2
    have e : -tensorLiouvilleDef_126 N.up y - tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y = C * ((C : ℝ)⁻¹ * -tensorLiouvilleDef_126 N.up y - (C : ℝ)⁻¹ * tensorLiouvilleDef_126 N.deriv_norm_integral_le_lem_2 y) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ val_fld_5610
    rw [hiu, coreArithmeticDef_2274] at det_le_lem_16
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1864
