module

public import Proofs.ConvexMeasure.ConvexMeasureNs188AbsAbsStruct
public import Proofs.ConvexMeasure.MatrixLinearNs1650CellConvexMeasureNs2114Part2
public import Proofs.ConvexMeasure.MatrixLinearNs1650ConvexMeasureEqPart3
public import Proofs.MatrixLinear.MatrixLinearNs2822LimitsCoreArithmeticLe
public import Proofs.MatrixLinear.MatrixLinearNs2822SumMem192Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370CalculusSubmoduleAbsExistsPart2

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1474
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 PlacedTensorLiouville.ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {N : ConvexMeasureCellNs8 M}

theorem convex_measure_prop_lem_408 (matrix_linear_eq_zero_lem_912 : ∀ a, N.up.schemes_curves_eq_lem_2 {a} = 0) {y : M.F}
    (h : ∀ j i : ℕ, HasHasseSchmidtDerivationKernel (N.polynomial_rings_eq_lem_74 fun a => convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) i (convexMeasureDef_80 p j a)) y y (i / (p : ℝ) ^ j))
    (D : ℕ) (t : (AlgClosureLoc6 p)ˣ) (ht : (t : AlgClosureLoc6 p) ^ p ^ D ≠ 1) :
    PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearExpansionNs (IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)) (convexMeasureDef_274 (N.tor p D t)⁻¹ • y) (3 / (p : ℝ) ^ D) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  set Λ : ℝ≥0 := (p : ℝ≥0) ^ D with hΛ
  have h_le_hyp_6862 : Λ ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp)
  have h_le_hyp_13098 : (Λ : ℝ) = (p : ℝ) ^ D := by rw [hΛ]; push_cast; rfl
  have h_lt_hyp_2188 : (0 : ℝ) < Λ := by rw [h_le_hyp_13098]; exact pow_pos (by exact_mod_cast Nat.pos_of_ne_zero hp) D
  obtain ⟨G, -, matrix_eq_lem_224, IsSumExistsPred28, hlt⟩ := N.convex_measure_eq_lem_7204 hp D
  set b : M.F := ConvexMeasureNs948.convexMeasureDef_366 0 (Λ • y) with h_step_hyp_54758
  have hb : ∀ a, b.step a = (Λ • y).step (⌈a⌉ : ℤ) := fun a => by
    rw [h_step_hyp_54758, ConvexMeasureNs948.convex_measure_eq_lem_932, sub_zero]
  have hint : ∀ a, b.step a = b.step (⌈a⌉ : ℤ) := fun a => by rw [hb, hb, Int.ceil_intCast]
  have hsy : ∀ a, (Λ • y).step a = y.step (a / Λ) := fun a => FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862 y a
  have low : ∀ n, MatrixLinearNs344.CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) n)) := by
    intro n l
    show (b.step (l : ℝ)).matrixLinearDef_58 (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 (AlgClosureLoc6 p) (-1) (-1) n)) ≤ b.step ((l - n : ℤ) : ℝ)
    rw [matrix_eq_lem_224, hb, hb, Int.ceil_intCast, Int.ceil_intCast, hsy, hsy]
    have e : (((l - n : ℤ) : ℝ) / Λ) = (l : ℝ) / Λ - n / (p : ℝ) ^ D := by
      rw [← h_le_hyp_13098]; push_cast; field_simp
    rw [e]
    exact h D n ((l : ℝ) / Λ)
  have matrix_linear_exists_lem_1318 : (t : AlgClosureLoc6 p) ≠ 0 := t.ne_zero
  have core_arithmetic_eq_lem_1284 : (t : AlgClosureLoc6 p) ≠ 1 := fun h1 => ht (by rw [h1, one_pow])
  have hu : ((N.tor p D t)⁻¹).1 = G.polynomial_rings_eq_lem_74 fun H => (t : AlgClosureLoc6 p)⁻¹ ^ H := by
    rw [matrix_eq_lem_224, ← map_inv, ConvexMeasureCellNs8.convex_measure_eq_lem_6262]
    simp only [Units.val_inv_eq_inv_val]
  have h_step_hyp_26934 := MatrixLinearNs2822.core_arithmetic_eq_lem_23274 G hint low matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 hu
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := MatrixLinearNs2822.core_arithmetic_eq_lem_9350 N.up y N.deriv_norm_integral_le_lem_2 D (t : AlgClosureLoc6 p)
  have exp_norm_le_lem_88 : ∀ r, (Λ • N.up).step r ≤ (MatrixLinearNs2822.convex_measure_le_lem_54 G).step (r - 1) := fun r => by
    rw [MatrixLinearNs2822.matrix_linear_eq_lem_9934, IsSumExistsPred28, FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862, ← h_le_hyp_13098]
    refine N.up.anti (div_le_div_of_nonneg_right ?_ h_lt_hyp_2188.le)
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have core_arithmetic_le_lem_5026 : ∀ r, (MatrixLinearNs2822.convex_measure_le_lem_54 G).step r ≤ (Λ • N.up).step (r - 0) := fun r => by
    rw [MatrixLinearNs2822.matrix_linear_eq_lem_9934, IsSumExistsPred28, FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862, ← h_le_hyp_13098, sub_zero]
    exact N.up.anti (div_le_div_of_nonneg_right (Int.le_ceil r) h_lt_hyp_2188.le)
  have matrix_exists_lem_240 : ∀ r, (Λ • N.deriv_norm_integral_le_lem_2).step r ≤ (MatrixLinearNs2822.matrixLinearDef_832 G).step (r - 0) := fun r => by
    rw [MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, hlt, FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862, sub_zero]
    refine le_iSup₂_of_le (f := fun b (_ : b > -((((1 - ⌈r⌉ : ℤ)) : ℝ) / (p : ℝ) ^ D)) => N.deriv_norm_integral_le_lem_2.step b) (r / Λ) ?_ le_rfl
    rw [← h_le_hyp_13098, gt_iff_lt, ← neg_div, div_lt_div_iff_of_pos_right h_lt_hyp_2188]
    have := Int.ceil_lt_add_one r
    push_cast
    linarith
  have artin_galois_le_lem_1608 : ∀ r, (MatrixLinearNs2822.matrixLinearDef_832 G).step r ≤ (Λ • N.deriv_norm_integral_le_lem_2).step (r - 1) := fun r => by
    rw [MatrixLinearNs2822.matrix_linear_eq_zero_lem_800, hlt, FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862]
    refine iSup₂_le fun c hc => N.deriv_norm_integral_le_lem_2.anti ?_
    rw [← h_le_hyp_13098, gt_iff_lt, ← neg_div] at hc
    have h2 : (r - 1) / Λ ≤ -(((1 - ⌈r⌉ : ℤ)) : ℝ) / Λ := by
      refine div_le_div_of_nonneg_right ?_ h_lt_hyp_2188.le
      have := Int.le_ceil r
      push_cast
      linarith
    linarith
  have core_arithmetic_le_lem_1694 : ∀ r, (Λ • y).step r ≤ b.step (r - 1) := fun r => by
    rw [hb]
    refine (Λ • y).anti ?_
    have := Int.ceil_lt_add_one (r - 1)
    linarith
  have sumDef_200 : ∀ r, b.step r ≤ (Λ • y).step (r - 0) := fun r => by
    rw [hb, sub_zero]
    exact (Λ • y).anti (Int.le_ceil r)
  have PolynomialRingsNs1186 := MatrixLinearNs2822.core_arithmetic_le_lem_2666 exp_norm_le_lem_88 core_arithmetic_le_lem_1694 matrix_exists_lem_240 ((t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
  have MatrixLinearNs1124 := MatrixLinearNs2822.core_arithmetic_le_lem_2666 core_arithmetic_le_lem_5026 sumDef_200 artin_galois_le_lem_1608 ((t : AlgClosureLoc6 p) : OnePoint (AlgClosureLoc6 p))
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, h_step_hyp_26934] at PolynomialRingsNs1186 MatrixLinearNs1124
  have hW : ∀ a, (IsConvexMeasureEqZeroPred22 N y ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)).step a =
      ((Λ : ℝ≥0) • convexMeasureDef_844 p (primeDef_168 p) (primeDef_210 N.up y N.deriv_norm_integral_le_lem_2) ((t : AlgClosureLoc6 p) ^ p ^ D : AlgClosureLoc6 p)).step (Λ * a) := by
    intro a
    rw [FilteredRingGrading.convex_measure_eq_lem_7182 h_le_hyp_6862, mul_div_cancel_left₀ _ h_lt_hyp_2188.ne']
    rfl
  have hV : ∀ a, (convexMeasureDef_274 (N.tor p D t)⁻¹ • y).step a = ((Λ • y).step (Λ * a)).matrixLinearDef_58 ((N.tor p D t)⁻¹).1 := by
    intro a
    rw [convex_measure_eq_lem_5926, hsy, mul_div_cancel_left₀ _ h_lt_hyp_2188.ne']
  have h3 : (3 : ℝ) / (p : ℝ) ^ D = 3 / Λ := by rw [h_le_hyp_13098]
  refine ⟨fun a => ?_, fun a => ?_⟩
  · rw [hW, hV, h3]
    refine (PolynomialRingsNs1186 (Λ * a)).trans ?_
    rw [convex_measure_eq_lem_3418]
    refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (sumDef_200 _)).trans (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ ((Λ • y).anti ?_))
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith
  · rw [hW, hV, h3]
    refine (CoreArithmeticNs170.Sub.core_arithmetic_le_lem_2282 _ (core_arithmetic_le_lem_1694 _)).trans ?_
    rw [← convex_measure_eq_lem_3418]
    refine (MatrixLinearNs1124 (Λ * a - 1)).trans (FilteredRingGrading.anti _ ?_)
    have : (Λ : ℝ) * (a - 3 / Λ) = Λ * a - 3 := by field_simp
    rw [this]
    linarith

