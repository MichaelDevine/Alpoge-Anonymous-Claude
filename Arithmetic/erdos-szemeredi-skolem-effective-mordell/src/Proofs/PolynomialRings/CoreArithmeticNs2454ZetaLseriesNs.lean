import Proofs.PolynomialRings.DDefsArtinGaloisNs1316
import Proofs.PolynomialRings.PlaneModelAlgebraicNumbers

noncomputable section
namespace Arithmetic2.CoreArithmeticNs2454
open NumberField Polynomial D

def ZetaLSeriesNs : Prop := ∀ a N d : ℕ, CoreArithmeticNs3096 a N d ((15 * a * N * d : ℝ) ^ (7 * 10 ^ 15 * d))

def Superelliptic : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      AbcStatement.ht t ≤ (15 * (m + 1) * d : ℝ) ^ (10 ^ 16 * d) * (1 + hU_2 f + Real.log |(discr F : ℝ)|)

def SmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth2 N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      AbcStatement.ht (P j / P i) ≤ (15 * N * d : ℝ) ^ (10 ^ 16 * d) * (1 + hP_2 G + Real.log |(discr F : ℝ)|)

def Plane : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* PlaneModel.AlgebraicNumbers)
  (G : MvPolynomial (Fin 2) K) (H : ℝ), Module.finrank ℚ K = d → G.totalDegree ≤ δ →
    PlaneModel.HasLargeHeight (MvPolynomial.map i G) → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → ∀ j,
      AbcStatement.ht (P j) ≤ (15 * δ * d : ℝ) ^ (10 ^ 17 * d) * (1 + H + Real.log |(discr K : ℝ)|)

end Arithmetic2.CoreArithmeticNs2454
