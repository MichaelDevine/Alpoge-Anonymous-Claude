import Proofs.WittSubspace.WittSubspaceNs334WittSubspaceNs1064
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleComputableExists38Part3

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace ConvexMeasureNs1670

variable (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem prime_eq_zero_lem_42 (ℓ : Nat.Primes) (n : A.X ℓ) : A.B.primePrimeDef_26 ℓ (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (ℓ : Nat.Primes) {n : A.X ℓ} (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 ℓ (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem sum_mem_of_prime_lem_12 (ℓ : Nat.Primes) {y : A.M.F} {R : ℕ} (hy : ConvexMeasureNs836 y R) {n : A.X ℓ} (hn : (A.mvpoly_poly_coeff_ne_zero_lem ℓ).convex_measure_eq_lem_7024 n = 0) :
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b y n = ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.B.primePrimeDef_26 ℓ (y.step i) n := by
  rw [(A.mvpoly_poly_coeff_ne_zero_lem ℓ).integral_eq_lem_404 y ((convex_measure_iff_lem_166.2 hy).convex_measure_eq_lem_52 one_pos) n hn]
  simp only [← A.B.prop_fld_2220]
  exact hy.sum_integral_mem_lem_10 (fun S => A.B.primePrimeDef_26 ℓ S n) (prime_eq_zero_lem_42 A ℓ n) (witt_subspace_eq_zero_of_prime_lem A ℓ hn)

theorem sum_mem_lem_1328 (u : ℤ) (e : ℕ) : matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e) = matrixDef_770 ((u : A.F), 1) e := by
  ext r i
  simp [matrixDef_770]

theorem sum_mem_lem_272 (f : ℕ → ℝ) : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, f (E.IsArtinGaloisLtPred2 i) =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), f (e + 1) := by
  refine Finset.sum_nbij' (fun i => (E.PolynomialRingsNs1248 - i).toNat) (fun e => E.PolynomialRingsNs1248 - e) ?_ ?_ ?_ ?_ fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast] at *
  all_goals first | (intros; omega) | (congr 1; omega)

theorem sum_mem_lem_1678 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), E.rho (e + 1) = E.PolynomialRingsNs1248 + ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem := by
  have abs_le_lem_2164 := E.sum_eq_lem_2284 0
  have zero : ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 0) = 0 := by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (E.polynomialRingsDef_1168 0) ⊥, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  rw [zero_add (2 * E.PolynomialRingsNs1248)] at abs_le_lem_2164
  refine (Finset.sum_range_sub (fun e => ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) _).trans ?_
  rw [zero, abs_le_lem_2164, A.mass_2, Finset.sum_add_distrib]
  simp [Data2.PolynomialRingsNs1248, add_comm]

theorem convex_measure_eq_zero_lem_272 (z : A.M.F) (R : ℕ) : (E.matrixLinearDef_1052 0).matrixDef_630 1 z R = 0 := by
  have e : E.matrixLinearDef_1052 0 = MatrixLinearNs1896.const ⊥ := MatrixLinearNs1896.ext (funext fun e' => (E.matrix_linear_eq_lem_8132 e').trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e').symm)
  rw [e, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, matrix_linear_eq_lem_10586, bot_inf_eq, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754,
    mul_zero, sub_zero]

theorem convex_measure_eq_lem_5724 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) {e : ℕ} (he : 2 * E.PolynomialRingsNs1248 < e) :
    (E.matrixLinearDef_1052 e).matrixDef_630 1 z R = z.integrable_integral_eq_of_tendsto_lem := by
  have top : E.matrixLinearDef_1052 e = MatrixLinearNs1896.const ⊤ := MatrixLinearNs1896.ext (funext fun e' => (E.abs_le_lem_1034 he e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm)
  rw [top, MatrixLinearNs1896.matrixDef_630, MatrixLinearNs1896.convex_measure_eq_of_matrix_det_lem_18 _ (by simp), MatrixLinearNs1896.convex_measure_eq_zero_lem_842, convex_measure_eq_lem_6178, top_inf_eq, matrixDef_52, sum_eq_lem_2432,
    Fin.sum_univ_eq_sum_range fun i => ConvexMeasureNs826.matrixLinearDef_900 (z.step (R - i)), ← hz.integral_eq_lem_234, ConvexMeasureNs826.mass_2, add_sub_cancel_right]

theorem sum_mem_lem_1984 {z : A.M.F} {R : ℕ} (hz : ConvexMeasureNs836 z R) : (E.h A.mass_2).matrixDef_630 1 z R =
    ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (E.matrixLinearDef_1052 (e + 1)).matrixDef_630 1 z R - E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
  have ae : (fun a : ℝ => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a < 0 then z.integrable_integral_eq_of_tendsto_lem else 0) =ᵐ[volume]
      fun a => (E.matrixLinearDef_1052 (E.IsArtinGaloisLtPred2 a)).matrixDef_630 1 z R - if a ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a (ha : a ≠ 0)
    simp only [le_iff_lt_or_eq, ha, or_false]
  have count : ∑ i ∈ Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248, (if (i : ℝ) ≤ 0 then z.integrable_integral_eq_of_tendsto_lem else 0) = E.PolynomialRingsNs1248 * z.integrable_integral_eq_of_tendsto_lem := by
    have : (Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) E.PolynomialRingsNs1248).filter (fun i : ℤ => (i : ℝ) ≤ 0) = Finset.Ioc (-(E.PolynomialRingsNs1248 : ℤ)) 0 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Ioc, Int.cast_nonpos]
      omega
    rw [← Finset.sum_filter, this]
    simp
  refine (integral_congr_ae ae).trans ?_
  rw [sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (fun a => ?_) (fun a ha => ?_) fun a ha => ?_]
  · simp only [mul_one, one_mul]
    rw [Finset.sum_sub_distrib, count, sum_mem_lem_272 A E fun e => (E.matrixLinearDef_1052 e).matrixDef_630 1 z R]
  · simp only [div_one, one_mul, Data2.IsArtinGaloisLtPred2, Int.ceil_intCast, Int.cast_nonpos, Int.ceil_nonpos]
  · have : ⌈a⌉ ≤ -(E.PolynomialRingsNs1248 : ℤ) := Int.ceil_le.2 (by simpa using ha)
    rw [convex_measure_eq_lem_5724 A E hz (by rw [Data2.IsArtinGaloisLtPred2]; omega), ite_eq_left (ha.trans (by simp)), sub_self]
  · have : (E.PolynomialRingsNs1248 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by simpa using ha)
    rw [show E.IsArtinGaloisLtPred2 a = 0 by rw [Data2.IsArtinGaloisLtPred2]; omega, convex_measure_eq_zero_lem_272,
      ite_eq_right (not_le.2 (lt_of_le_of_lt (by positivity) ha)), sub_self]

end ConvexMeasureNs1670

open ConvexMeasureNs1670 in
theorem convex_measure_eq_lem_556 (h : WittSubspaceNs1064) : ConvexMeasureNs1670 := by
  intro A k E ℓ u z R h₀ hu hoff fin hz
  have convexMeasureDef_462 := E.convex_measure_eq_lem_882 hoff.1
  rw [E.convex_measure_ne_zero_lem_170 hoff] at convexMeasureDef_462
  have steps := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * E.PolynomialRingsNs1248)) =>
    h A E ℓ h₀ hu hoff fin hz (e + 1)
  rw [sum_mem_of_prime_lem_12 A ℓ convexMeasureDef_462 ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).abs_eq_zero_lem_218 _ 0).2.1]
  simp only [E.matrix_linear_eq_lem_7882 hoff, ← sum_mem_lem_1328]
  rw [sum_mem_lem_272 A E fun e => A.B.primePrimeDef_26 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e))) _, sum_mem_lem_1984 A E hz, sumPrimeDef_2]
  refine le_trans (le_of_eq ?_) steps
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_mem_lem_1678 A E]
  ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
