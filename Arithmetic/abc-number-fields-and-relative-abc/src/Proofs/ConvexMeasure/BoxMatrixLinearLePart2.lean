import Proofs.ConvexMeasure.BoxPrime280Part2

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace ConvexMeasureNs2128

theorem matrix_linear_le_lem_1636 (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.suppSumDef ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem log_prime_eq_lem_8 (eq : CoreArithmeticNs3882) (fin : CoreArithmeticNs528) {A : ConvexMeasureReductionNs} {y z : A.M.F} {R : ℕ} (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.suppSumDef ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).2

theorem sum_integral_mem_lem_8 {A : ConvexMeasureReductionNs} {y : A.M.F} {R : ℝ} (hy : ConvexMeasureNs1194 y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.deg_ne_lem (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.deg_ne_lem (y.step (i * 1)) :=
  ConvexMeasureNs1194.sum_integral_mem_lem_10 one_pos hy A.deg_ne_lem A.matrix_linear_eq_zero_lem_1686 A.matrix_log_prime_eq_zero_lem (by rwa [mul_one])

theorem log_prime_le_of_sum_lem (merge : CoreArithmeticNs1126.CoreArithmeticNs2800) (sup : CoreArithmeticNs2056.IsConvexMeasureLePred40) {A : ConvexMeasureReductionNs} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y R) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.suppSumDef ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : ConvexMeasureNs1194 y 1 R := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 : ConvexMeasureNs1194 z 1 R := convex_measure_iff_lem_166.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366 A.deg_ne_lem A.matrix_linear_eq_zero_lem_1686 (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have h_step_hyp_48574 := sum_integral_mem_lem_8 my (r := R) le_rfl
  have IsPolynomialRingsIffPred36 := sum_integral_mem_lem_8 witt_subspace_eq_lem_2366 (r := R) le_rfl
  have h_eq_hyp_4076 := sum_integral_mem_lem_8 (my.box one_pos witt_subspace_eq_lem_2366) (r := 2 * R) (by push_cast; linarith)
  push_cast at h_eq_hyp_4076
  simp only [ConvexMeasureReductionNs.D, h_step_hyp_48574, IsPolynomialRingsIffPred36, h_eq_hyp_4076]
  linarith

end ConvexMeasureNs2128

open ConvexMeasureNs2128 in
theorem convex_measure_prop_lem_652 (merge : CoreArithmeticNs1126.CoreArithmeticNs2800) (sup : CoreArithmeticNs2056.IsConvexMeasureLePred40) (eq : CoreArithmeticNs3882)
    (fin : CoreArithmeticNs528) : ConvexMeasureNs2128 := by
  intro A y z R hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  refine ⟨fun ℓ => matrix_linear_le_lem_1636 A ℓ y z, fun s => ?_⟩
  have hs := (log_prime_eq_lem_8 eq fin polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (matrix_linear_le_lem_1636 A ℓ y z)
  have ht := log_prime_le_of_sum_lem merge sup hR polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz
  have diff_on_diff_exists_lem_8 : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.suppSumDef _ y z)]
  nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.Box
