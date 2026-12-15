import Proofs.ConvexMeasure.PlacedTensorLiouvilleWittSubspaceLe
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventually
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumMemCoprime
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3
import Proofs.WittSubspace.WittSubspaceNs806AbsLe760
import Proofs.CombinatoricsGraph.WittSubspaceNs806MvpolyPolyTot
import Proofs.WittSubspace.PlacedTensorLiouvillePadicLogSum
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleConvexMeasure14
import Proofs.ConvexMeasure.PlacedTensorLiouvilleProdEq2
import Proofs.MatrixLinear.PlacedTensorLiouvilleLogCardLe
import Proofs.ConvexMeasure.ConvexMeasureNs1404ConvexMeasureEq
import Proofs.ConvexMeasure.ConvexMeasureNs1404LogLe1504

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
open PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs62
open PlacedTensorLiouville.ConvexMeasureNs62
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A)
theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_le_lem_3282 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (artinGaloisDef_1432 :
    d.IsLogPrimeSumExistsPred4 C₀)
    (hC : 16 * C₀ + 416 ≤ C) : d.IsLogPrimeCoprimeExistsPred4 C := by
  intro k E p hp
  exact ⟨MatrixLinearNs110.convex_measure_prop_lem_1248 E.toData2 E.fin (CombinatoricsGraphSumsNs.prime_ne_zero_of_coprime_lem ℚ hp),
      CombinatoricsGraphSumsNs.log_prime_le_of_coprime_lem_2 d E h₀ artinGaloisDef_1432 hC hp⟩


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_2298 {C : ℝ} (hC : 16 * 90 + 416 ≤
    C) : d.IsLogPrimeCoprimeExistsPred4 C :=
  ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_le_lem_3282 d (h₀ := by norm_num)
      (artinGaloisDef_1432 := ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_5204 d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_le_lem_1526 {C₀ C : ℝ} (hC₀ :
    d.IsLogPrimeSumExistsPred4 C₀)
    (hC : C₀ + 96 ≤ C) : d.IsPadicValLogPrimeExistsPred C := by
  intro k E h₀
  exact ⟨WittSubspaceNs806.IsPrimeSumPrimeLePred E, WittSubspaceNs806.log_prime_sum_le_lem_16 E, WittSubspaceNs806.log_sum_le_of_prime_lem_48 d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => WittSubspaceNs806.padic_val_sum_le_lem d E ℓ h₀ hu hoff fin hz⟩


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_2686 {C : ℝ} (hC : 90 + 96 ≤
    C) : d.IsPadicValLogPrimeExistsPred C :=
  ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_le_lem_1526 d (hC₀ :=
      ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_5204 d
      (le_refl (90 : ℝ))) hC


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_prop_of_log_abs_lem_6 {C₁ C₂ C₃ C : ℝ} (star :
    d.IsPrimeCoprimeDisjointEqPred C₁)
    (hC₁ : 0 ≤ C₁) (artinGaloisDef_1432 : d.ConvexMeasureNs630 C₂) (hC₂ : 0 ≤ C₂) (h_lt_hyp_1176 : 0 ≤ C₃)
    (h_step_hyp_31662 : ∀ (z : A.M.F) (R : ℕ) (x : ℚ), A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R → 1 ≤ |x| →
      d.matrixDef_868 (MatrixLinearNs110.matrixDef_310 z R) (matrixDef_836 x R) ≤ z.integrable_integral_eq_of_tendsto_lem * Real.log |(x : ℝ)| + C₃ * R ^ 2 *
          Real.log (2 * R)) (hC : C₁ + 8 * C₂ + 2 * C₃ + 329 ≤ C) : d.IsCoprimeLePred6 C := by
  intro a b c E R₀ R₁ ν ha hab add core_arithmetic_eq_of_prime_lem_4 hR₀ hR₁
    fin range polynomial_rings_eq_lem_4394 off
  have h : CoreArithmeticNs1568.WittSubspaceNs66 a b c E R₀ R₁ ν := ⟨ha, hab, add, core_arithmetic_eq_of_prime_lem_4, hR₀, hR₁, fin, range, polynomial_rings_eq_lem_4394, off⟩
  have PolynomialRingsNs1248 := h.PolynomialRingsNs1248
  have hx : (1 : ℚ) ≤ c / a := (one_le_div (by positivity)).2
                                                 (by exact_mod_cast add ▸ Nat.le_add_right a b)
  have tower := h_step_hyp_31662 _ R₀ (c / a) (fin 0) (h.int 0) (hx.trans (le_abs_self _))
  rw [abs_of_nonneg (by positivity), Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast] at tower
  have above := h.InjSurjStruct d star
  have below := h.IsPolynomialRingsLePred d tower
  have sections := artinGaloisDef_1432 h.primeCardDef ν (2 * E.PolynomialRingsNs1248) (by rw [h.core_arithmetic_le_lem_5328]; omega)
  simp only [CoreArithmeticNs1568.WittSubspaceNs66.primeCardDef, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one,
      Fin.reduceCastSucc,
    Nat.cast_one, Nat.cast_mul, Nat.cast_two, mul_one] at sections
  change _ ≤ d.logSumDef_18 ν (h.primeCardDef.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) at sections
  have m₁ := CoreArithmeticNs1568.log_le_lem_942 (m := 2 * E.PolynomialRingsNs1248 + 2 * R₁) (n := E.PolynomialRingsNs1248) (by omega) (by nlinarith)
  have m₂ := CoreArithmeticNs1568.log_le_lem_942 (m := 4 * R₀ + 3) (n := E.PolynomialRingsNs1248) (by omega) (by nlinarith)
  have m₃ := CoreArithmeticNs1568.log_le_lem_942 (m := (2 * R₀ + 2) * (2 * R₁) + (2 * E.PolynomialRingsNs1248 + 2 * R₁)) (n := E.PolynomialRingsNs1248)
      (by omega) (by nlinarith)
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
  have convexMeasureDef_696 : n ^ 2 * L ≤ n ^ 3 * L := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by norm_num)) hL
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


theorem _root_.ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_2712 {C : ℝ} (hC : 200 + 8 * 90
    + 2 * 160 + 329 ≤ C) :
    d.IsCoprimeLePred6 C :=
  ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_prop_of_log_abs_lem_6 d (star :=
      ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.convex_measure_eq_lem_554 d
      (le_refl (200 :
          ℝ))) (hC₁ := by norm_num) (artinGaloisDef_1432 := ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404.log_prime_sum_le_lem_26 d
                                        (le_refl (90 : ℝ)))
      (hC₂ := by norm_num) (h_lt_hyp_1176 := by norm_num)
    (h_step_hyp_31662 := fun _ _ _ hfin hz hx => CoreArithmeticNs2276.log_abs_le_lem_44 d hfin hz hx) hC

end ConvexMeasureNs62
end ExplicitBounds.WittSubspaceNs330.ConvexMeasureNs1404
