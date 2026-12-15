module

public import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasure14

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)

theorem convex_measure_eventually_lem_28 : ∀ᶠ C in atTop, d.IsCoprimeLePred6 C := by
  obtain ⟨C₁, star, hC₁⟩ := (d.witt_subspace_eventually_lem_26.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₂, artinGaloisDef_1432, hC₂⟩ := (d.log_prime_sum_eventually_lem.and (eventually_ge_atTop 0)).exists
  obtain ⟨C₃, h_lt_hyp_1176, h_step_hyp_31662⟩ := d.log_abs_le_lem_44
  filter_upwards [eventually_ge_atTop (C₁ + 8 * C₂ + 2 * C₃ + 329)] with C hC a b c E R₀ R₁ ν ha hab add core_arithmetic_eq_of_prime_lem_4 hR₀ hR₁
    fin range polynomial_rings_eq_lem_4394 off
  have h : CoreArithmeticNs1568.WittSubspaceNs66 a b c E R₀ R₁ ν := ⟨ha, hab, add, core_arithmetic_eq_of_prime_lem_4, hR₀, hR₁, fin, range, polynomial_rings_eq_lem_4394, off⟩
  have PolynomialRingsNs1248 := h.PolynomialRingsNs1248
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower := h_step_hyp_31662 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower
  have above := h.InjSurjStruct d star
  have below := h.IsPolynomialRingsLePred d tower
  have sections := artinGaloisDef_1432 h.primeCardDef ν (2 * E.PolynomialRingsNs1248) (by rw [h.core_arithmetic_le_lem_5328]; omega)
  simp only [CoreArithmeticNs1568.WittSubspaceNs66.primeCardDef, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one, Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.logSumDef_18 ν (h.primeCardDef.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) at sections
  have m₁ := CoreArithmeticNs1568.log_le_lem_942 (m := 2 * E.PolynomialRingsNs1248 + 2 * R₁) (n := E.PolynomialRingsNs1248) (by omega) (by nlinarith)
  have m₂ := CoreArithmeticNs1568.log_le_lem_942 (m := 4 * R₀ + 3) (n := E.PolynomialRingsNs1248) (by omega) (by nlinarith)
  have m₃ := CoreArithmeticNs1568.log_le_lem_942 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.PolynomialRingsNs1248 + 2 * R₁)) (n := E.PolynomialRingsNs1248) (by omega) (by nlinarith)
  have n₀ : (R₀ : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast (by omega : R₀ ≤ E.PolynomialRingsNs1248)
  have n₁ : (R₁ : ℝ) ≤ E.PolynomialRingsNs1248 := by exact_mod_cast (by omega : R₁ ≤ E.PolynomialRingsNs1248)
  have r₀ : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have r₁ : (0 : ℝ) ≤ R₁ := R₁.cast_nonneg
  generalize (E.PolynomialRingsNs1248 : ℝ) = n at *
  have hn : 1 ≤ n := r₀.trans n₀
  have two : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have l₀ : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log two_pos (by linarith)
  have l₁ : Real.log (2 * R₀) ≤ Real.log (2 * n) := Real.log_le_log (by positivity) (by linarith)
  have l₂ : Real.log (2 * (2 * n)) ≤ 2 * Real.log (2 * n) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith
  have l₃ : 0 ≤ Real.log (2 * R₀) := Real.log_nonneg (by linarith)
  generalize Real.log (2 * n) = L at *
  have hL : 0 ≤ L := two.trans l₀
  have convexMeasureDef_696 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hn (by norm_num)) hL
  have e₁ : Real.log 2 * (R₁ * n) ≤ L * (n * n) := by gcongr
  have e₂ : Real.log 2 * (4 * R₁ * (n + R₀)) ≤ L * (4 * n * (n + n)) := by gcongr
  have e₃ : 2 * R₁ * (C₃ * R₀ ^ 2 * Real.log (2 * R₀) + 3 * coreArithmeticDef_2634 (4 * R₀ + 3)) ≤
      2 * n * (C₃ * n ^ 2 * L + 3 * (32 * n ^ 2 * L)) := by
    have := combinatorics_graph_le_lem_294 (4 * R₀ + 3)
    gcongr
  have e₄ : C₂ * (2 * n) ^ 2 * Real.log (2 * (2 * n)) ≤ C₂ * (2 * n) ^ 2 * (2 * L) := by gcongr
  have e₅ := mul_le_mul_of_nonneg_left convexMeasureDef_696 hC₁
  have e₆ := mul_le_mul_of_nonneg_left convexMeasureDef_696 hC₂
  have e₇ := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ n ^ 3 * L)
  have e₈ : 0 ≤ (R₁ : ℝ) ^ 2 * Real.log c := mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg c)
  linarith

end ConvexMeasureNs62
end PlacedTensorLiouville
