import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Measure.MeasureComplexTendsto
import Proofs.Measure.MeasureIntegralComplex28


namespace AuxNs288
namespace Core

open Complex

theorem complex_lem_207 (z : ℂ) (hz : ∀ n : ℕ, z ≠ -(n : ℂ)) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + z))
      (digamma z + (Real.eulerMascheroniConstant : ℂ)) := by
  exact AuxNs198.complex_lem_45 z hz

theorem complex_log_le_lem_2 (σ t : ℝ) (h₂ : 2 ≤ σ) (h₃ : σ ≤ 3) :
    (logDeriv Gammaℝ ((σ : ℂ) + (t : ℂ) * I)).re ≤ Real.log (|t| + 2) / 2 := by
  exact AuxNs198.complex_log_le_lem σ t h₂ h₃

end Core
end AuxNs288
