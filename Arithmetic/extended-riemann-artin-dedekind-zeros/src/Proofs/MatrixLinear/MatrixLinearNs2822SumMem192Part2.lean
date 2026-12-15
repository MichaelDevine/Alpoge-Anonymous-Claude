module

public import Proofs.CoreArithmetic.MatrixLinearNs344IntegerCoreArithmeticEqPart2
public import Proofs.CoreArithmetic.MatrixLinearNs344CoreArithmeticNs1918Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleCoreArithmeticEqPart2

@[expose] public section

open Polynomial
open scoped BigOperators NNReal
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
open ConvexMeasureNs2026 ConvexMeasureNs826 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs344
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} (G : CoreArithmeticNs506 M)

theorem sum_mem_lem_192 {J : Type} (s : Finset J) (a : J → K) (c : J → ℤ → K) :
    G.polynomial_rings_eq_lem_74 (fun H => ∑ j ∈ s, a j * c j H) = ∑ j ∈ s, a j • G.polynomial_rings_eq_lem_74 (c j) :=
  G.convex_measure_eq_lem_644 fun i => by
    simp only [G.convex_measure_eq_lem_7614, Finset.sum_mul, smul_mul_assoc, Finset.sum_smul, smul_smul]
theorem matrix_linear_eq_zero_lem_1708 : G.polynomial_rings_eq_lem_74 (fun _ => 0) = 0 := G.convex_measure_eq_lem_644 fun i => by simp [G.convex_measure_eq_lem_7614]
theorem matrix_linear_eq_zero_lem_1524 {c : ℤ → K} {s : Set ℤ} (h : ∀ H ∉ s, c H = 0) : IsSubmoduleAbsExistsPred2 (G.polynomial_rings_eq_lem_74 c) ≤ IsSubmoduleAbsExistsPred2 (G.card_abs_prod_le_lem s) := by
  rw [convex_measure_iff_lem_86 (G.convex_measure_eq_lem_302 s), CoreArithmeticNs506.card_abs_prod_le_lem, ← G.convex_measure_eq_lem_974]
  congr 1 with H
  by_cases hH : H ∈ s <;> simp [hH, h]

private theorem artin_galois_iff_lem_76 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (v : M.W) : f.1 v ∈ linearRecurrenceDef (IsSubmoduleAbsExistsPred2 f) :=
  ⟨fun _ => v, trivial, rfl⟩

theorem matrix_linear_eq_zero_lem_1478 {c : ℤ → K} {i : ℤ} (h : ∀ H < i, c H = 0) (v : M.W) :
    (G.polynomial_rings_eq_lem_74 c).1 v ∈ linearRecurrenceDef (G.suppSumProdDef i) :=
  matrix_linear_le_lem_818 (G.convex_measure_eq_lem_3070 i ▸ matrix_linear_eq_zero_lem_1524 G fun H hH => h H (not_le.1 hH)) (artin_galois_iff_lem_76 _ v)
theorem matrix_linear_mem_lem_1706 {c : ℤ → K} {i : ℤ} (h : ∀ H ≥ i, c H = 0) (v : M.W) :
    (G.polynomial_rings_eq_lem_74 c).1 v ∈ linearRecurrenceDef (G.core_arithmetic_le_lem_36 i) :=
  matrix_linear_le_lem_818 (G.convex_measure_eq_lem_46 i ▸ matrix_linear_eq_zero_lem_1524 G fun H hH => h H (not_lt.1 hH)) (artin_galois_iff_lem_76 _ v)
theorem matrix_linear_eq_lem_1978 {s : Set ℤ} {v : M.W} (core_arithmetic_eq_lem_15176 : (G.card_abs_prod_le_lem s).1 v = v) {c c' : ℤ → K}
    (h : ∀ H ∈ s, c H = c' H) : (G.polynomial_rings_eq_lem_74 c).1 v = (G.polynomial_rings_eq_lem_74 c').1 v := by
  have e : c * s.indicator 1 = c' * s.indicator 1 :=
    funext fun H => by by_cases hH : H ∈ s <;> simp [hH, h]
  rw [← core_arithmetic_eq_lem_15176]
  change (G.polynomial_rings_eq_lem_74 c * G.card_abs_prod_le_lem s).1 v = (G.polynomial_rings_eq_lem_74 c' * G.card_abs_prod_le_lem s).1 v
  rw [CoreArithmeticNs506.card_abs_prod_le_lem, ← G.convex_measure_eq_lem_974, ← G.convex_measure_eq_lem_974, e]
theorem matrix_linear_eq_lem_4598 (b : ℤ) (n : ℕ) :
    convexMeasureDef_578 K (-1) (b + 1) (n + 1) = convexMeasureDef_578 K (-1) b n + convexMeasureDef_578 K (-1) b (n + 1) := by
  funext i
  simp only [convexMeasureDef_578, Pi.add_apply]
  rw [← Int.cast_add, ← Ring.choose_succ_succ, add_assoc]
theorem matrix_linear_prop_lem_1394 {P : ℤ → M.Sub Unit} (anti : Antitone P)
    (h : ∀ n, CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n))) (R n : ℕ) :
    CoreArithmeticNs1918 P n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) R n)) := by
  induction R generalizing n with
  | zero => exact core_arithmetic_prop_lem_2184 G anti h n
  | succ R ih =>
    rcases n with _ | n
    · rw [MatrixLinearNs344.core_arithmetic_eq_lem_25258, G.convex_measure_eq_lem_1564]
      exact CoreArithmeticNs1918.mvpoly_poly_eq_lem
    · rw [Nat.cast_succ, MatrixLinearNs2822.matrix_linear_eq_lem_4598, G.convex_measure_eq_lem_2044]
      exact ((ih n).mono anti n.le_succ).add (ih (n + 1))
def convex_measure_le_lem_54 : M.F := G.convexMeasureDef_8.convex_measure_eq_lem_126 (-(1 / 2))
def matrixLinearDef_832 : M.F := G.w'.convex_measure_eq_lem_126 (1 / 2)

theorem matrix_linear_eq_lem_9934 (a : ℝ) : (convex_measure_le_lem_54 G).step a = G.suppSumProdDef ⌈a⌉ := by
  rw [convex_measure_le_lem_54, FilteredRingGrading.convex_measure_eq_zero_lem_412, G.convex_measure_eq_lem_3514, sub_neg_eq_add, add_sub_cancel_right]
theorem matrix_linear_eq_zero_lem_800 (a : ℝ) : (matrixLinearDef_832 G).step a = G.core_arithmetic_le_lem_36 (1 - ⌈a⌉) := by
  rw [matrixLinearDef_832, FilteredRingGrading.convex_measure_eq_zero_lem_412, G.convex_measure_eq_lem_2332, sub_sub, add_halves, Int.ceil_sub_one, neg_sub]
theorem matrix_linear_eq_zero_lem_1574 : (convex_measure_le_lem_54 G).integrable_integral_eq_of_tendsto_lem + (matrixLinearDef_832 G).integrable_integral_eq_of_tendsto_lem = 0 := by
  rw [convex_measure_le_lem_54, matrixLinearDef_832, FilteredRingGrading.convex_measure_eq_zero_lem_802, FilteredRingGrading.convex_measure_eq_zero_lem_802, G.convex_measure_ne_lem_58.integrable_integral_eq_of_tendsto_lem]
  ring
theorem abs_eq_lem_942 (R : ℕ) (m : ℤ) :
    IsCompl ((convex_measure_eq_lem_3002 R (convex_measure_le_lem_54 G)).step m) ((convex_measure_eq_lem_3002 R (matrixLinearDef_832 G)).step (1 - m)) := by
  rw [← Int.cast_one, ← Int.cast_sub, convex_measure_eq_lem_3178, convex_measure_eq_lem_3178, matrix_linear_eq_lem_9934,
    matrix_linear_eq_zero_lem_800, Int.ceil_intCast, Int.ceil_intCast, sub_sub_cancel]
  split_ifs <;> first | omega | exact isCompl_top_bot | exact isCompl_bot_top | exact G.convex_measure_prop_lem_14 m
def convexMeasureDef_462 (b : M.F) (R : ℕ) : MatrixLinearNs1560 M :=
  ⟨convex_measure_eq_lem_3002 R (convex_measure_le_lem_54 G), convex_measure_eq_lem_3002 R (matrixLinearDef_832 G), convex_measure_eq_lem_3002 R b, R, convex_measure_eq_lem_1544 _ _, convex_measure_eq_lem_1544 _ _,
    convex_measure_eq_lem_1544 _ _, abs_eq_lem_942 G R⟩

theorem matrix_linear_le_lem_638 (T : MatrixLinearNs1560 M) (e : ℕ) : CoreArithmeticStepNs2 T.A T.A' T.P e T.R ≤ T.matrixLinearDef_14.polynomialRingsDef_1168 e := by
  refine le_iInf (α := M.Sub (Fin e)) fun v => ?_
  intro f hf
  obtain ⟨h₁, h₂⟩ := matrix_linear_mem_lem_2462.1 hf
  fin_cases v
  · refine ⟨f, (matrix_linear_iff_lem_502 _ _).2 fun j => (h₁ j).1, ?_⟩
    show arithmeticAction M.W (matrixDef_736 1 e) f = f
    rw [matrix_det_coeff_ne_zero_lem, core_arithmetic_eq_lem_248]
  · refine ⟨fun j => f j.rev, (matrix_linear_iff_lem_502 _ _).2 fun j => ?_,
      funext fun i => (MatrixLinearNs1560.matrix_linear_eq_lem_6196 e _ i).trans (congrArg f (Fin.rev_rev i))⟩
    have h := (h₁ j.rev).2
    rw [show e - 1 - (j.rev : ℕ) = j by rw [Fin.val_rev]; omega] at h
    exact h
  · refine ⟨arithmeticAction M.W (sumDef_528 K e) f, (matrix_linear_iff_lem_502 _ _).2 fun j => ?_, ?_⟩
    · have h := h₂ j
      rw [MatrixLinearNs1560.P, Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at h
      exact h
    · show arithmeticAction M.W (matrixDef_736 (MatrixLinearNs1560.convexMeasureDef_14 K 2) e) _ = f
      rw [core_arithmetic_eq_lem_6568, mul_eq_one_comm.1 (MatrixLinearNs1560.matrix_linear_eq_lem_7482 e), core_arithmetic_eq_lem_248]
def matrix_linear_eq_of_mvpoly_poly_lem_274 (K : Type) [Field K] (R m : ℕ) (H : ℤ) : K[X] :=
  if H ∈ Set.Icc (-R : ℤ) R then (X - C 1) ^ m * X ^ (R - H).toNat else 0

variable {R m : ℕ} {H : ℤ}

private theorem submodule_le_of_witt_mvpoly_lem (z : M.F) (n : ℕ) :
    z.step (R - n : ℤ) ≤ (convex_measure_eq_lem_3002 R z).step ((R : ℝ) - n) := by
  exact_mod_cast core_arithmetic_le_lem_1256 z (R := R) (m := R - n) (by omega)

theorem coeff_eq_zero_lem_50 (h : H ∈ Set.Icc (-R : ℤ) R) : matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H = (X - C 1) ^ m * X ^ (R - H).toNat :=
  if_pos h
theorem coeff_eq_zero_lem_290 {i : ℕ} (h : H < R - i) : (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).coeff i = 0 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_274
  split_ifs
  · rw [coeff_mul_X_pow', if_neg (by omega)]
  · exact coeff_zero i
theorem coeff_nat_deg_eq_zero_lem_26 {i : ℕ} (h : (R + m : ℤ) - i < H) : (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).coeff i = 0 := by
  unfold matrix_linear_eq_of_mvpoly_poly_lem_274
  split_ifs with hH
  · refine coeff_eq_zero_of_natDegree_lt (natDegree_mul_le.trans_lt ?_)
    have := natDegree_pow_le_of_le m (natDegree_X_sub_C_le (1 : K))
    have := hH.2
    rw [natDegree_X_pow]
    omega
  · exact coeff_zero i
theorem coeff_deg_lt_lem_4 : (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).degree < (2 * R + m + 1 : ℕ) := by
  refine degree_lt_iff_coeff_zero _ _ |>.2 fun i hi => ?_
  by_cases hH : H ∈ Set.Icc (-R : ℤ) R
  · exact coeff_nat_deg_eq_zero_lem_26 (by have := hH.1; omega)
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_274, if_neg hH, coeff_zero]

private theorem coeff_deg_nat_deg_eq_zero_lem : (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).natDegree < 2 * R + m + 1 := by
  by_cases h : matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H = 0
  · simp [h]
  · exact (natDegree_lt_iff_degree_lt h).2 coeff_deg_lt_lem_4

theorem coeff_le_lem_126 (h : H ∈ Set.Icc (-R : ℤ) R) (j : ℕ) : (taylor 1 (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H)).coeff j =
    if m ≤ j then convexMeasureDef_578 K (-1) R (j - m) H else 0 := by
  have hn : (((R - H).toNat : ℕ) : ℤ) = -1 * H + R := by have := h.2; omega
  rw [coeff_eq_zero_lem_50 h, taylor_mul, taylor_pow, taylor_pow, map_sub, taylor_X, taylor_C,
    add_sub_cancel_right, coeff_X_pow_mul']
  split_ifs
  · simp only [convexMeasureDef_578, C_1, coeff_X_add_one_pow]
    rw [← hn, Ring.choose_natCast, Int.cast_natCast]
  · rfl
theorem artin_galois_eq_lem_9922 (h : H ∈ Set.Icc (-R : ℤ) R) {t : K} (ht : t ≠ 0) :
    (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).eval t = (t - 1) ^ m * t ^ R * t⁻¹ ^ H := by
  rw [coeff_eq_zero_lem_50 h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, eval_pow, eval_X, mul_assoc]
  congr 1
  rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 h.2), zpow_sub₀ ht, zpow_natCast, inv_zpow,
    div_eq_mul_inv]
variable (R m) in
def coeffSumDef_2 (v : M.W) (i : Fin (2 * R + m + 1)) : M.W := (G.polynomial_rings_eq_lem_74 fun H => (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).coeff i).1 v

theorem coeff_eq_of_sum_lem_16 (v : M.W) (T : K[X] →ₗ[K] K[X]) (r : ℕ) :
    ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r • coeffSumDef_2 G R m v i =
      (G.polynomial_rings_eq_lem_74 fun H => (T (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H)).coeff r).1 v := by
  have e : (fun H => (T (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H)).coeff r) = fun H =>
      ∑ i : Fin (2 * R + m + 1), (T (X ^ (i : ℕ))).coeff r * (matrix_linear_eq_of_mvpoly_poly_lem_274 K R m H).coeff i := by
    funext H
    conv_lhs => rw [as_sum_range' _ _ coeff_deg_nat_deg_eq_zero_lem]
    rw [map_sum, finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, mul_comm]
  rw [e, sum_mem_lem_192 G]
  simp [coeffSumDef_2]
variable {b : M.F} {v : M.W}

theorem artin_galois_mem_lem_730 (low : ∀ n, CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)))
    (core_arithmetic_eq_lem_15176 : (G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R)).1 v = v) (hb : v ∈ linearRecurrenceDef (b.step (R - m : ℤ))) :
    coeffSumDef_2 G R m v ∈ (CoreArithmeticStepNs2 (convexMeasureDef_462 G b R).A (convexMeasureDef_462 G b R).A' (convexMeasureDef_462 G b R).P (2 * R + m + 1) R).1 := by
  refine matrix_linear_mem_lem_2462.2 ⟨fun i => ⟨matrix_linear_le_lem_818 (submodule_le_of_witt_mvpoly_lem _ _) ?_, matrix_linear_le_lem_818 (submodule_le_of_witt_mvpoly_lem _ _) ?_⟩, fun j => ?_⟩
  · rw [matrix_linear_eq_lem_9934, Int.ceil_intCast]
    exact matrix_linear_eq_zero_lem_1478 G (fun H hH => coeff_eq_zero_lem_290 hH) v
  · rw [matrix_linear_eq_zero_lem_800, Int.ceil_intCast]
    exact matrix_linear_mem_lem_1706 G (fun H hH => coeff_nat_deg_eq_zero_lem_26 (by have := i.2; omega)) v
  have h := coeff_eq_of_sum_lem_16 G v (taylor 1) j (R := R) (m := m)
  simp only [taylor_X_pow, C_1, coeff_X_add_one_pow,
    matrix_linear_eq_lem_1978 G core_arithmetic_eq_lem_15176 fun H hH => coeff_le_lem_126 hH j] at h
  refine matrix_linear_le_lem_818 (core_arithmetic_le_lem_1256 b (m := R - j) (by omega)) ?_
  rw [co, h]
  by_cases hj : m ≤ j
  · have := matrix_linear_prop_lem_1394 G (fun x y hxy => b.anti (Int.cast_le.2 hxy)) low R (j - m) (R - m)
      ⟨fun _ => v, hb, rfl⟩
    rw [show (R - m : ℤ) - ((j - m : ℕ) : ℤ) = R - j by omega] at this
    simp only [hj]
    exact this
  · simp only [hj, if_false, matrix_linear_eq_zero_lem_1708 G]
    exact zero_mem _
theorem matrix_linear_eq_lem_13990 (core_arithmetic_eq_lem_15176 : (G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R)).1 v = v) {t : K} (ht : t ≠ 0) :
    arithmeticAction M.W (matrixDef_770 (t, 1) _) (coeffSumDef_2 G R m v) () =
      ((t - 1) ^ m * t ^ R) • (G.polynomial_rings_eq_lem_74 fun H => t⁻¹ ^ H).1 v := by
  have h := coeff_eq_of_sum_lem_16 G v (taylor t) 0 (R := R) (m := m)
  simp only [taylor_coeff_zero, eval_pow, eval_X] at h
  simp only [matrix_sum_iff_lem_12, matrixDef_770, one_pow, mul_one]
  rw [h, matrix_linear_eq_lem_1978 G core_arithmetic_eq_lem_15176 (c' := ((t - 1) ^ m * t ^ R) • fun H : ℤ => t⁻¹ ^ H)
    fun H hH => artin_galois_eq_lem_9922 hH ht, G.convex_measure_eq_lem_6316]
  rfl
theorem matrix_linear_mem_lem_368 [Infinite K]
    (low : ∀ n, CoreArithmeticNs1918 (fun l : ℤ => b.step l) n (G.polynomial_rings_eq_lem_74 (convexMeasureDef_578 K (-1) (-1) n)))
    (core_arithmetic_eq_lem_15176 : (G.card_abs_prod_le_lem (Set.Icc (-R : ℤ) R)).1 v = v) {l : ℤ} (hl : l ≤ R) (hb : v ∈ linearRecurrenceDef (b.step l))
    {t : K} (h₀ : t ≠ 0) (h₁ : t ≠ 1) :
    (G.polynomial_rings_eq_lem_74 fun H => t⁻¹ ^ H).1 v ∈ linearRecurrenceDef (((convexMeasureDef_462 G b R).matrixLinearDef_14.matrixLinearDef_38.convex_measure_eq_lem_120 (t, 1)).step l) := by
  have hp : (convexMeasureDef_462 G b R).matrixLinearDef_14.MatrixLinearNs2764 (t, 1) := ⟨by simp, fun v => by
    fin_cases v <;> simp [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, MatrixLinearNs1560.matrixLinearDef_14, MatrixLinearNs1560.convexMeasureDef_14, h₀, add_neg_eq_zero, h₁]⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, l = R - m := ⟨(R - l).toNat, by omega⟩
  have hidx : (convexMeasureDef_462 G b R).matrixLinearDef_14.IsArtinGaloisLtPred2 ↑(R - m : ℤ) = 2 * R + m + 1 := by
    simp [Data2.IsArtinGaloisLtPred2, MatrixLinearNs1560.matrix_linear_le_lem_2180, convexMeasureDef_462]
    omega
  rw [Data2.convex_measure_ne_zero_lem_170 _ hp, Data2.matrix_linear_eq_lem_7882 _ hp, hidx, ← Submodule.smul_mem_iff _
    (mul_ne_zero (pow_ne_zero m (sub_ne_zero.2 h₁)) (pow_ne_zero R h₀)), ← matrix_linear_eq_lem_13990 G core_arithmetic_eq_lem_15176 h₀]
  exact ⟨_, matrix_linear_le_lem_638 _ _ (artin_galois_mem_lem_730 G low core_arithmetic_eq_lem_15176 hb), rfl⟩
end PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2822
