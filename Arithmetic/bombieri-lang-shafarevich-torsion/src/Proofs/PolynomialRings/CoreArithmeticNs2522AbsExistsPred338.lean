import Proofs.CoreArithmetic.CoreArithmeticUnitPart40
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixMatrix124
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic640

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Arithmetic2.AbelianHeights MvPolynomial CombinatoricsGraphNs334

def IsAbsExistsPred338 (g M : ℕ) : Set (CoreArithmeticNs3768 g M → ℂ) :=
  {p | ∃ τ, Siegel τ ∧ ∃ c : ℂ, c ≠ 0 ∧ p = c • matrixDef_668 M τ}

def polynomialRingsDef_148 (g M : ℕ) : ℕ := (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) + 2 * 12 ^ (4 * (g + 1).factorial * g) +
  M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial) + (g + 2) ^ 2

noncomputable def polynomialRingsDef_376 {K : Type} [CommRing K] {g : ℕ} (M : ℕ) (ζ : K) (b : CoreArithmeticNs3768 g M) :
    MvPowerSeries (Sym2 (Fin g)) K := fun d =>
  ∑ v ∈ Fintype.piFinset fun _ : Fin g => Finset.Icc (-d.degree : ℤ) d.degree with
    (∀ i, (M : ℤ) ∣ v i - (b.1 i : ℕ)) ∧ ∀ i j, d s(i, j) = (v i + v j).natAbs ^ 2,
      ζ ^ ((∑ i, v i * (b.2 i : ℕ)) % M ^ 2).toNat

def IsMvpolyPolyIffPred10 : Prop := ∀ g M : ℕ, coreArithmeticDef_1530 g ≤ M → 4 ∣ M → ∀ p : CoreArithmeticNs3768 g M → ℂ, p ∈ IsAbsExistsPred338 g M ↔
  (∃ χ, PolynomialRingsNs452 χ ∧ ∀ c, p (χ c) ≠ 0) ∧ ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (abelianHeightsDef_650 (polynomialRingsDef_148 g M)) →
    (∀ q ∈ IsAbsExistsPred338 g M, eval q G = 0) → eval p G = 0

def IsMvpolyPolyCoeffIffPred8 : Prop := ∀ g M : ℕ, coreArithmeticDef_1530 g ≤ M → 4 ∣ M → ∀ (k : ℕ) (G : MvPolynomial (CoreArithmeticNs3768 g M) ℂ),
  G.IsHomogeneous k → ((∀ q ∈ IsAbsExistsPred338 g M, eval q G = 0) ↔ ∀ d : _ →₀ ℕ, d.degree ≤ polynomialRingsDef_148 g M ^ 3 * k →
    MvPowerSeries.coeff d (aeval (polynomialRingsDef_376 M (ex (2 / M ^ 2))) G) = 0)

def IsPolynomialRingsExistsPred494 : Prop := ∀ g M : ℕ, coreArithmeticDef_1530 g ≤ M → 4 ∣ M → ∀ (K : Type) [Field K] (i s : K →+* ℂ),
  (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → ∃ (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M) (ε : CoreArithmeticNs3768 g M → ℂ),
    (∀ c, ε c ^ M = 1) ∧ ∀ y : CoreArithmeticNs3768 g M → K, i ∘ y ∈ IsAbsExistsPred338 g M →
      ∃ q ∈ IsAbsExistsPred338 g M, ∀ c, s (y c) = ε c * q (σ c)

def _root_.CombinatoricsGraphNs334.System.IsPolynomialRingsPropPred2 {σ ι S γ : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ}
    (X : System σ ι S B) (χ : γ → ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ≠ 0) ∧ ∀ ξ ∈ X.reduced, (∀ c, δ * ‖X.value s ξ‖ ≤ ‖X.value s ξ (χ c)‖) → ξ ∈ K

end CoreArithmeticNs2522
