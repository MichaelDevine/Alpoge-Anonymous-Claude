module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank
public import Proofs.AbelianHeights.AbelianHeightsRootsNsPrime144
public import Proofs.ArtinGalois.Bounded2PolyLogHeight
public import Proofs.ArtinGalois.PolynomialRingsNs518LogHeightExists

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def IsMvpolyPolyIdealIffPred : Prop :=
  ∀ (m : ℕ) (L : ℕ → Type) [∀ j, Field (L j)] [∀ j, CharZero (L j)] (ρ : ∀ j, Fin m → L j) (U : Ultrafilter ℕ),
    ∃ P₀ : Ideal (MvPolynomial (Fin m) ℚ), P₀.IsPrime ∧ (∀ G, G ∈ P₀ ↔ ∀ᶠ j in U, aeval (ρ j) G = 0) ∧
      ∀ᶠ j in U, ∀ G ∈ P₀, aeval (ρ j) G = 0

def PolynomialRingsNs990 : Prop :=
  ∀ (k n : ℕ) (P₀ : Ideal (MvPolynomial (Fin (k + 1)) ℚ)) (q : MvPolynomial (Fin (k + n + 1)) ℚ), P₀.IsPrime →
    q ∉ Ideal.map (rename (primeDef_144 (n := n))) P₀ →
    ∃ (G₀ : MvPolynomial (Fin (k + 1)) ℚ) (D : ℕ), G₀ ∉ P₀ ∧
      ∀ (L : Type) [Field L] [CharZero L] (ρ : Fin (k + 1) → L), (∀ G ∈ P₀, aeval ρ G = 0) → aeval ρ G₀ ≠ 0 →
        ∀ Z : Finset L, D < Z.card → ∃ x : Fin n → L, (∀ i, x i ∈ Z) ∧ aeval (coreArithmeticDef_2378 ρ x) q ≠ 0

def IsMatrixLinearEqZeroPred26 : Prop :=
  ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic N (k + 2) → ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ C : ℝ, ∃ C' : ℝ,
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, IsInjEqPred ρ →
      ∀ (x₀ : L) (x : Fin (n + 1) → L), prodDef_158 ρ x₀ ≠ 0 →
        (∀ i, prodDef_158 ρ (x i) ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_158 ρ x₀ = prodDef_158 ρ (x i)) ∧
          logHeight₁ x₀ ≤ logHeight₁ (x i) ∧
          log |(discr L : ℝ)| ≤ κ * (logHeight₁ (x i) + primeSpectrumLogHeightSumDef ρ + e)) →
        ∑ i, logHeightDef_10 ρ (x i) ≤ sumPrimeSpectrumDef_2 (IsPrimeSpectrumAbsExistsPred6 ρ ∪ ⋃ i, IsPrimeSpectrumAbsExistsPred8 ρ (x i)) +
          ε * logHeight (coreArithmeticDef_2378 ρ x) + log |(discr L : ℝ)| + e * C →
        logHeight₁ (x 0) ≤ C'

def WittSubspaceNs850 : Prop :=
  LogHeightFinrankStruct4 → FinrankStruct154 → IsLogHeightFinrankExistsPred2 → Arithmetic2.V.Bounded2.LogHeightSumStruct2 →
    Arithmetic2.AbelianHeightsNs152.PrimeSpectrumAbsStruct6 → IsMatrixLinearEqZeroPred26

def IsTensorLiouvilleEqPred52 : Prop :=
  IsMvpolyPolyIdealExistsPred194 → IsMvpolyPolyIdealIffPred → PolynomialRingsNs990 → IsMatrixLinearEqZeroPred26 → Arithmetic2.PolynomialRingsNs518.IsLogHeightFinrankNcardExistsPred →
    ∀ (N k e : ℕ) (κ : ℝ), Hyperbolic N (k + 2) → IsLogHeightDiscrFinrankExistsPred14 N k e κ

end Arithmetic2.AbelianHeightsRootsNs
