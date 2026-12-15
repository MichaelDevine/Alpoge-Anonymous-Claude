import Proofs.WittSubspace.CoreArithmeticNs174MvpolyPolyPred184Part2
import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart3
import Proofs.WittSubspace.CombinatoricsGraphNs30WittSubmoduleWittPart2
import Proofs.WittSubspace.ArtinGaloisNs60Frames2Part2
import Proofs.CoreArithmetic.SuperellipticMvpolyPolySupp

noncomputable section
namespace Arithmetic2.WittSubspaceNs64
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module AbcStatement V
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6)

structure ComplexAnalyticNs64 (E F : Type) [Field E] [Field F] [Algebra E F] (d : ℕ) {φ ζ : Type}
    (z : φ → ζ → F) where
  θ : F
  ε : φ → F
  g : Fin d → E
  a : φ × Option ζ → Fin d → E
  root : θ ^ d + ∑ j, g j • θ ^ (j : ℕ) = 0
  schemes_curves_ne_zero_lem_170 : IntermediateField.adjoin E {θ} = ⊤
  mvpolyPolyDef_1202 : ∀ f o, o.elim 1 (z f) * ε f = ∑ j, a (f, o) j • θ ^ (j : ℕ)

namespace ComplexAnalyticNs64
variable {E F : Type} [Field E] [Field F] [Algebra E F] {d : ℕ} {φ ζ : Type} [Fintype φ]
  {z : φ → ζ → F}
  (κ : ComplexAnalyticNs64 E F d z)
def mvpolyPolyIdealDef (β : φ → F) (N : ℕ) : F := ∑ f, κ.ε f ^ N / β f
def sumDef_50 : F := d * κ.θ ^ (d - 1) + ∑ j, κ.g j • ((j : ℕ) * κ.θ ^ ((j : ℕ) - 1))
def wittSubspaceDef_534 (β : φ → F) (N M : ℕ) : E := (Algebra.norm E
    (κ.mvpolyPolyIdealDef β N) * Algebra.norm E κ.sumDef_50 ^ M)⁻¹
end ComplexAnalyticNs64

def WittSubspaceNs6 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d →
  (∀ (x : 𝓞 F) (m : ℕ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧
    ht (y : F) ≤ Real.log m + C * (1 + Real.log |(discr F : ℝ)|)) ∧
  ∀ (x : (F →+* ℂ) → ℂ) (L : ℝ), 0 ≤ L →
      (∀ τ, x (ComplexEmbedding.conjugate τ) = star (x τ) ∧ ‖x τ‖ ≤ 1) →
    ∃ y : F, (∀ τ : F →+* ℂ, ‖τ y - x τ‖ ≤ Real.exp (-L)) ∧ ht y ≤
        L + C * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic2.WittSubspaceNs64
