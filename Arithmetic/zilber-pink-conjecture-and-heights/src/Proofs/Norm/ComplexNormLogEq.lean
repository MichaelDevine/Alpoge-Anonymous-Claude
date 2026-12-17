import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Measure.MeasureIntegralComplexEq13
import Proofs.Measure.MeasureIntegralComplexNeZero
import Proofs.Measure.MeasureComplexFilterEq2
import Proofs.Measure.MeasureComplexFilterEq3

namespace AuxNs288
namespace Core

open Complex

theorem aux_eq_lem_8150 (x : ℝ) (n : ℕ) (hn : 2 ≤ n) (hnx : (n : ℝ) ≤ x) : auxDef_2695 x n = x - n := by
  exact AuxNs147.aux_eq_lem_7782 x n hn hnx

theorem complex_eq_lem_633 (x : ℝ) (hx : 2 ≤ x) (s : ℂ) (h₀ : s ≠ 0) (h₁ : s ≠ -1) :
    integralComplexDef_3 x s = (((x : ℂ) - 2) - ((x : ℂ) - 1) * (2 : ℂ) ^ (s + 1) + (x : ℂ) ^ (s + 1)) /
      (s * (s + 1)) := by
  exact AuxNs147.complex_eq_lem_291 x hx s h₀ h₁

theorem aux_eq_lem_8041 (x : ℝ) (hx : 2 ≤ x) : integralComplexDef_3 x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  exact AuxNs147.aux_eq_lem_11927 x hx

theorem log_eq_lem_67 (x : ℝ) (hx : 2 ≤ x) :
    integralComplexDef_3 x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  exact AuxNs147.log_eq_lem_82 x hx

theorem norm_le_of_complex_lem_172 (x : ℝ) (hx : 2 ≤ x) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    ‖integralComplexDef_3 x ρ‖ ≤ (x ^ (3 / 2 : ℝ) + 4 * x) / ‖ρ * (ρ + 1)‖ := by
  exact AuxNs147.norm_le_of_complex_lem_5 x hx ρ hρ

theorem complex_norm_le_lem_163 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ)))‖ ≤ x * Real.log x + 2 * x := by
  exact AuxNs147.complex_norm_le_lem_144 x hx

theorem complex_norm_le_lem_140 (x : ℝ) (hx : 2 ≤ x) :
    ‖∑' k : ℕ, integralComplexDef_3 x (-(2 * (k : ℂ) + 1))‖ ≤ 2 * x := by
  exact AuxNs147.complex_norm_le_lem_167 x hx

end Core
end AuxNs288
