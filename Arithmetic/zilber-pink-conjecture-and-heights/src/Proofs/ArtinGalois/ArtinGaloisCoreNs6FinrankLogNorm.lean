import Mathlib
import Proofs.ArtinGalois.GArtinGalois778
import Proofs.MatrixLinear.JMatrixLinearNs120

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.ArtinGaloisCoreNs6

noncomputable section

def IsFinrankLogNormLePred : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ x : F,
    Real.log ‖(x : ℂ)‖ ≤ (Module.finrank ℚ F : ℝ) * AbelianHeightsNs446.affineHeight x

def IsFinrankExistsPred84 : Prop :=
  ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → ∀ r : ℂ, r ^ 2 ∈ F →
    ∃ F' : IntermediateField ℚ ℂ, F ≤ F' ∧ r ∈ F' ∧ FiniteDimensional ℚ F' ∧
      Module.finrank ℚ F' ≤ 2 * Module.finrank ℚ F

def IsMatrixDetIffPred2 : Prop :=
  ∀ (L : PeriodPair) (β : ℂ) (g : Matrix (Fin 2) (Fin 2) ℤ), PolynomialRingsNs360.J.MatrixLinearNs120 g → 0 < g.det →
    β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ →
    β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ →
      ∃ w : ℂ, ∀ z : ℂ, β * z ∈ L.lattice ↔ ∃ k : ℤ, z - (k : ℂ) * w ∈ L.lattice

def IsLogLePred32 : Prop :=
  ∀ x : ℝ, 1 ≤ x → Real.log (6 * x) ≤ 8 * x ^ ((1 : ℝ) / 4)

end

end PolynomialRingsNs360.G.ArtinGaloisCoreNs6
