import Proofs.WittSubspace.Bounded2ConvexMeasureNs1442

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville CoreArithmeticNs3666 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs1316

theorem prime_eq_zero_lem_42 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) : A.B.primePrimeDef_26 q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).matrix_eq_lem_1346, Closed2.card_abs_eq_zero_lem_12 n.pt.2]

theorem witt_subspace_eq_zero_of_prime_lem (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    A.B.primePrimeDef_26 q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := Closed2.card_mem_lem_6 (ι := Unit) n.pt.2
  rw [Closed2.matrix_mem_lem_262] at top
  rw [CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220, (A.mvpoly_poly_coeff_ne_zero_lem q).core_arithmetic_eq_lem_14748, top]
  exact mul_eq_zero_of_right _ hn

theorem prime_eq_zero_lem_40 (A : ConvexMeasureReductionNs) (q : Nat.Primes) (n : A.X q) : logPrimeDef_4 A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [logPrimeDef_4, prime_eq_zero_lem_42 A q n, mul_zero, add_zero]
  exact A.matrix_linear_eq_zero_lem_1686

theorem convex_measure_eq_zero_of_prime_lem_8 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0) :
    logPrimeDef_4 A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [logPrimeDef_4, witt_subspace_eq_zero_of_prime_lem A q hn, mul_zero, add_zero]
  exact A.matrix_log_prime_eq_zero_lem

theorem integral_eq_of_prime_lem_4 (A : ConvexMeasureReductionNs) (q : Nat.Primes) {n : A.X q} {y : A.M.F} (hn : (A.mvpoly_poly_coeff_ne_zero_lem q).convex_measure_eq_lem_7024 n = 0)
    (hy : A.ConvexMeasureReductionNs2 y) : A.logPrimeDef_12 q n y = -∫ a, logPrimeDef_4 A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.primePrimeDef_26 q (y.step a) n :=
    (FilteredRingGrading.integrable_eq_lem_136 hy.1 (fun S => A.B.primePrimeDef_26 q S n) (prime_eq_zero_lem_42 A q n) (witt_subspace_eq_zero_of_prime_lem A q hn)).const_mul _
  have h_integral_eq_hyp : (A.mvpoly_poly_coeff_ne_zero_lem q).b y n = ∫ a, A.B.primePrimeDef_26 q (y.step a) n := by
    simp only [(A.mvpoly_poly_coeff_ne_zero_lem q).integral_eq_lem_404 y hy.1 n hn, CoreArithmeticNs2482.primePrimeDef_26, A.B.prop_fld_2220]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.integrable_le_lem_16 hy
  simp only [ConvexMeasureReductionNs.logPrimeDef_12, ConvexMeasureReductionNs.D, logPrimeDef_4, h_integral_eq_hyp]
  rw [integral_add hd hb, integral_const_mul]
  simp only [ConvexMeasureReductionNs.deg_ne_lem]
  ring

theorem sum_mem_lem_2088 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end ConvexMeasureNs1316

open ConvexMeasureNs1316 in
theorem convex_measure_eq_lem_6032 : ConvexMeasureNs1316 := by
  intro A q n y R hn hy hR
  rw [integral_eq_of_prime_lem_4 A q hn hy,
    hR.sum_integral_mem_lem_10 (logPrimeDef_4 A q n) (prime_eq_zero_lem_40 A q n) (convex_measure_eq_zero_of_prime_lem_8 A q hn),
    sum_mem_lem_2088 R fun a => logPrimeDef_4 A q n (y.step a)]

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
