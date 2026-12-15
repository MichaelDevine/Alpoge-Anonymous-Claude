import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666

namespace CoreArithmeticNs1654

variable {A : ConvexMeasureReductionNs} {n : ℕ}

theorem core_arithmetic_iff_lem_1058 (U : A.M.Sub Unit) : ConvexMeasureNs2026.ConvexMeasureNs836 (FilteredRingGrading.propIndicator U : A.M.F) 1 := by
  refine ⟨fun a => ?_, FilteredRingGrading.convex_measure_le_lem_3596 U (by norm_num),
    FilteredRingGrading.convex_measure_eq_lem_5914 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [FilteredRingGrading.convex_measure_le_lem_1502, h₀, h₁]

theorem core_arithmetic_eq_lem_11644 (N : ℕ) (y : A.M.F) : A.D ((N : ℝ≥0) • y) = N * A.D y := by
  have e := A.convex_measure_eq_lem_1554 (N : ℝ≥0) 0 y
  rw [FilteredRingGrading.convex_measure_eq_lem_2798] at e
  rw [e, NNReal.coe_natCast]

theorem combinatorics_graph_eq_lem_1390 (g : SchemesCurvesNs400) (y : A.M.F) : norm_integral_eq_of_measurable_lem (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = norm_integral_eq_of_measurable_lem y.matrix_linear_eq_lem_3254 := by
  have e : (A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y).matrix_linear_eq_lem_3254 = A.toConvexMeasureNs210.matrix_linear_eq_lem_120 g y.matrix_linear_eq_lem_3254 := by
    rw [FilteredRingGrading.matrix_linear_eq_lem_3254, A.toConvexMeasureNs210.convex_measure_eq_lem_6816]; rfl
  rw [e, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, ← (A.toConvexMeasureNs210.convex_measure_eq_lem_2734 g).dist_eq y.matrix_linear_eq_lem_3254 0,
    A.toConvexMeasureNs210.convex_measure_eq_zero_lem_490]

end CoreArithmeticNs1654

namespace CoreArithmeticNs104.CoreArithmeticNs1444
variable {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (h : K.CoreArithmeticNs1444)
include h

private theorem core_arithmetic_le_lem_3278 : K.S.coreArithmeticDef_2634 ≤ K.D₀ :=
  h.coreArithmeticDef_2634.trans ((div_le_self h.core_arithmetic_le_lem_4924.le (h.convex_measure_le_lem_26 60)).trans h.low.2.2.1)

private theorem core_arithmetic_prop_lem_758 {c : ℕ} {y : A.M.F} (hy : K.ConvexMeasureNs408 c y) (hc : c ≤ K.Q ^ 200) :
    K.S.AbelianHeightsNs112 y := by
  obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
  have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 200 := by exact_mod_cast hc
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  refine ⟨polynomial_rings_eq_lem_7266, hI.mono ((Nat.mul_le_mul_right _ hc).trans h.low.1), hD.trans ?_⟩
  calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.D₀ := mul_le_mul_of_nonneg_right hc' h.core_arithmetic_le_lem_4090.le
    _ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 200).le h_step_hyp_18308) h.core_arithmetic_le_lem_4090.le
    _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1

private theorem core_arithmetic_eq_lem_2654 {y : A.M.F} (hy : K.CoreArithmeticNs2922 y) : K.S.AbelianHeightsNs112 y := by
  obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
  have IsCoreArithmeticExistsPred468 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have q : K.Q ^ 10 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)
  refine ⟨polynomial_rings_eq_lem_7266, hI.mono ((Nat.mul_le_mul_right _ q).trans h.low.1), hD.trans ?_⟩
  calc (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 200 * K.ρ * K.D₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468)
          h.core_arithmetic_le_lem_4090.le
    _ ≤ K.S.AbelianHeightsNs490 := h.low.2.1

private theorem core_arithmetic_eq_lem_16182 (transfer : HeightTransfer) : CoreArithmeticStruct174 K := by
  have CoreArithmeticNs646 := h.core_arithmetic_le_lem_4090
  have IsCoreArithmeticExistsPred468 : (0 : ℝ) ≤ K.ρ := Nat.cast_nonneg _
  have h_step_hyp_18308 : (1 : ℝ) ≤ K.ρ := by exact_mod_cast h.convex_measure_le_lem_3906
  have coreArithmeticDef_2634 := h.core_arithmetic_le_lem_3278
  refine ⟨fun c y hy hc => h.core_arithmetic_prop_lem_758 hy hc, ?mid, fun y hy => h.core_arithmetic_eq_lem_2654 hy, ?mono, ?mv, ?box,
    ?smul, ?card_eq_lem_318, ?step, ?ind, ?zero⟩
  case mid =>
    intro c y hy hc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    have hc' : (c : ℝ) ≤ (K.Q : ℝ) ^ 10 := by exact_mod_cast hc
    refine ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hc), hD.trans ?_⟩
    calc (c : ℝ) * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.D₀ := mul_le_mul_of_nonneg_right hc' CoreArithmeticNs646.le
      _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (h.core_arithmetic_le_lem_4584 10).le h_step_hyp_18308) CoreArithmeticNs646.le
  case mono =>
    intro c c' y hy hcc
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266, hI.mono (Nat.mul_le_mul_right _ hcc),
      hD.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc) CoreArithmeticNs646.le)⟩
  case mv =>
    intro g y polynomial_rings_eq_lem_7266
    have hD : A.D (g • y) = A.D y := A.convex_measure_eq_lem_2552 g polynomial_rings_eq_lem_7266
    refine ⟨hD, CoreArithmeticNs1654.combinatorics_graph_eq_lem_1390 g y, fun c hy => ?_, fun hy => ?_, fun hy => ?_⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
    · obtain ⟨-, hI, h_step_hyp_13630⟩ := hy
      exact ⟨polynomial_rings_eq_lem_7266.matrix_linear_eq_lem_120 g, CoreArithmeticNs1618.convex_measure_le_lem_210 hI g, hD ▸ h_step_hyp_13630⟩
  case box =>
    intro c c' y y' hy hy' hcc
    have q : K.Q ^ 60 ≤ K.Q ^ 200 := Nat.pow_le_pow_right (by have := h.prop_fld_278; omega) (by norm_num)
    have hc : c ≤ K.Q ^ 200 := by omega
    have hc' : c' ≤ K.Q ^ 200 := by omega
    have hB := (transfer K.S y y' (h.core_arithmetic_prop_lem_758 hy hc) (h.core_arithmetic_prop_lem_758 hy' hc')).1
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    obtain ⟨h_eq_hyp_1952, hI', hD'⟩ := hy'
    refine ⟨polynomial_rings_eq_lem_7266.box h_eq_hyp_1952, (hI.box hI').mono ?_, ?_⟩
    · rw [← add_mul]
      exact Nat.mul_le_mul_right _ (Nat.le_succ _)
    push_cast
    linarith
  case smul =>
    intro N c y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, by rw [mul_assoc]; exact hI.smul N, ?_⟩
    rw [CoreArithmeticNs1654.core_arithmetic_eq_lem_11644, Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg N)
  case card_eq_lem_318 =>
    intro y hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    refine ⟨polynomial_rings_eq_lem_7266.smul _, (hI.smul K.k).mono (by rw [one_mul]; exact h.nodes.2.1), ?_⟩
    rw [Nat.cast_one, one_mul, CoreArithmeticNs1654.core_arithmetic_eq_lem_11644]
    exact (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg _)).trans h.nodes.2.2.1
  case step =>
    intro c y l hy
    obtain ⟨polynomial_rings_eq_lem_7266, hI, hD⟩ := hy
    exact ⟨polynomial_rings_eq_lem_7266.2 l, (K.S.witt_subspace_eq_of_mvpoly_poly_lem_350.box.step y _ l polynomial_rings_eq_lem_7266 hI).trans hD⟩
  case ind =>
    intro N T x hT IsPolyCoeffNatDegLePred6 hN hx
    have h_le_hyp_5122 := h.core_arithmetic_prop_lem_758 hx (h.core_arithmetic_le_lem_702 200)
    obtain ⟨fx, h_eq_hyp_9140, h_coeff_ne_zero_hyp_14⟩ := hx
    have matrixLinearDef_580 : A.ConvexMeasureReductionNs2 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) := (ConvexMeasureReductionNs.ConvexMeasureReductionNs2.propIndicator hT).smul _
    have h_step_hyp_37866 : ConvexMeasureNs2026.ConvexMeasureNs836 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T : A.M.F) (N * 1) :=
      (CoreArithmeticNs1654.core_arithmetic_iff_lem_1058 T).smul N
    have hN' : (N : ℝ) ≤ K.ρ := by exact_mod_cast hN
    have h_le_hyp_1460 : (0 : ℝ) ≤ (K.Q : ℝ) ^ 9 * K.D₀ := mul_nonneg (h.core_arithmetic_le_lem_4584 9).le CoreArithmeticNs646.le
    have h_step_hyp_36800 : A.D ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by
      rw [CoreArithmeticNs1654.core_arithmetic_eq_lem_11644, A.convex_measure_eq_lem_822]
      calc (N : ℝ) * -A.deg_ne_lem T ≤ N * ((K.Q : ℝ) ^ 9 * K.D₀) :=
            mul_le_mul_of_nonneg_left IsPolyCoeffNatDegLePred6 (Nat.cast_nonneg _)
        _ ≤ K.ρ * ((K.Q : ℝ) ^ 9 * K.D₀) := mul_le_mul_of_nonneg_right hN' h_le_hyp_1460
        _ = (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
    have h_le_hyp_12198 : (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.core_arithmetic_le_lem_48 (by norm_num)) IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    have h_le_hyp_9270 : 2 ≤ K.Q ^ 10 :=
      le_trans (by norm_num) (h.core_arithmetic_le_lem_4868 (i := 0) (j := 10) (by norm_num))
    have h_le_hyp_11670 : K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.le_mul_of_pos_left _ (by omega)
    have h_det_hyp_42 : K.CoreArithmeticNs2922 ((N : ℝ≥0) • FilteredRingGrading.propIndicator T) :=
      ⟨matrixLinearDef_580, h_step_hyp_37866.mono (by rw [mul_one]; exact hN.trans h_le_hyp_11670), h_step_hyp_36800.trans h_le_hyp_12198⟩
    refine ⟨h_det_hyp_42, ?_⟩
    have hB := (transfer K.S x _ h_le_hyp_5122 (h.core_arithmetic_eq_lem_2654 h_det_hyp_42)).1
    have two : 2 * K.ρ ≤ K.Q ^ 10 * K.ρ := Nat.mul_le_mul_right _ h_le_hyp_9270
    refine ⟨fx.box matrixLinearDef_580, (h_eq_hyp_9140.box h_step_hyp_37866).mono (by omega), ?_⟩
    have PolynomialRingsNs244 : K.D₀ ≤ (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ :=
      le_mul_of_one_le_left CoreArithmeticNs646.le (one_le_mul_of_one_le_of_one_le (h.convex_measure_le_lem_26 9) h_step_hyp_18308)
    have h_step_hyp_52376 : 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ := by
      have e := h.witt_subspace_le_of_submodule_lem_4 (i := 9) (j := 10) (by norm_num)
      calc 100 * ((K.Q : ℝ) ^ 9 * K.ρ * K.D₀) = 100 * (K.Q : ℝ) ^ 9 * K.ρ * K.D₀ := by ring
        _ ≤ (K.Q : ℝ) ^ 10 * K.ρ * K.D₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e IsCoreArithmeticExistsPred468) CoreArithmeticNs646.le
    rw [Nat.cast_one, one_mul] at h_coeff_ne_zero_hyp_14
    linarith
  case zero =>
    refine ⟨ConvexMeasureReductionNs.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by rw [zero_mul]; exact ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20, ?_⟩
    rw [A.witt_subspace_eq_lem_1384, Nat.cast_zero, zero_mul]

end CoreArithmeticNs104.CoreArithmeticNs1444

theorem core_arithmetic_eq_lem_17508 : IsCoreArithmeticEqPred2862 := fun transfer _ _ _ h => h.core_arithmetic_eq_lem_16182 transfer

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
