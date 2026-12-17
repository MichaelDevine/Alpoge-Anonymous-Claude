import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Calculus.ComplexDerivNorm8
import Proofs.Integration.IntegralComplexNorm2
import Proofs.Calculus.ComplexDerivNormEqZero
import Proofs.Complex.ComplexLog2
import Proofs.Calculus.ComplexDerivFilterEqZero4
import Proofs.Calculus.ComplexDerivFilterMem
import Proofs.Topology.ComplexFilterDistLe2

namespace AuxNs288
namespace Core

open Complex

theorem complex_norm_ne_zero_of_deriv_lem (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : complexNormExpDef_14 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) :
    ∃ κ : ℝ, ∀ s : ℂ, F s ≠ 0 →
      (logDeriv F s).re = κ + complexSumDef_42 F (fun ρ => (s.re - 1 / 2) / ‖s - ρ‖ ^ 2) := by
  exact AuxNs4514.complex_norm_ne_zero_of_deriv_lem F hF hG hz

theorem complex_sum_mem_of_finset_lem_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : auxDef_214 (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (complexLogDef_8 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  exact AuxNs4514.complex_sum_mem_of_finset_lem_2 S F c m a b Q hF hsym σ t hσ

theorem log_sum_le_of_complex_lem_2 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, complexDerivNormDef_18 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : auxDef_214 (fun s => ∏ j ∈ S, F j s)) (t : ℝ) :
    ∑ j ∈ S, complexSumDef_42 (F j) (fun ρ => 1 / (1 + (ρ.im - t) ^ 2)) ≤
      ∑ j ∈ S, (Real.log (Q j) + 3 * ((a j + b j + m j : ℕ) : ℝ) * (1 + Real.log (|t| + 2))) := by
  exact AuxNs4514.log_sum_le_of_complex_lem_2 S F c m a b Q hF hsym t

end Core
end AuxNs288
