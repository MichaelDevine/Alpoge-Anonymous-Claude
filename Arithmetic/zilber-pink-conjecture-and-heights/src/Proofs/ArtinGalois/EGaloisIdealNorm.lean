import Proofs.ArtinGalois.EPolynomialRingsMaps
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.E
open Matrix Complex NumberField Filter Topology
def IsGaloisIdealNormIdealExistsPred : Prop := PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs2664.top) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (σ : L ≃ₐ[K] L) (r : ℕ), 0 < r → ∃ (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime ∧ ¬ p ∣ r ∧ Q.IsMaximal ∧
    Ideal.absNorm (Q.under (𝓞 K)) = p ∧ IsArithFrobAt (𝓞 K) σ Q ∧
    (p : ℝ) ≤ (Module.finrank ℚ L + Real.log |(discr L : ℝ)| + Real.log r + 2) ^ c
end PureShimura.E
