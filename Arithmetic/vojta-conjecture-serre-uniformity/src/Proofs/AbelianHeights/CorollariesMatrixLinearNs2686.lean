module
public import Proofs.AbelianHeights.CorollariesNumberFieldSchemesCurvesStruct92

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def MatrixLinearNs2686 {p : ℕ} (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  J.trace = 0 ∧ ∀ a : ZMod p, a ^ 2 + J.det ≠ 0

def IsAbelianHeightsExistsPred46 {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e J, IsInjZmodEqZeroPred W p e ∧ MatrixLinearNs2686 J ∧ ∀ σ, ∃ s : ℤˣ, ∀ a b,
    schemesCurvesDef_452 W σ (e a) = e b → schemesCurvesDef_452 W σ (e (a ᵥ* J)) = (s : ℤ) • e (b ᵥ* J)

def IsAbelianHeightsExistsPred52 {F : Type} [Field F] (W : WeierstrassCurve F) : Prop :=
  ∀ (σ : F →+* ℂ) (L : PeriodPair), IsAbelianHeightsEqPred336 (W.map σ) L → ∀ α : ℂ,
    (∀ ω ∈ L.lattice, α * ω ∈ L.lattice) → ∃ n : ℤ, α = n

def abelianHeightsDef_344 : ℕ := 2 ^ 2 ^ 160

def FinrankPrimeStruct10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    abelianHeightsDef_344 ≤ p → 2 * finrank ℚ F + 1 < p → IsAbelianHeightsExistsPred46 W p →
      ht (jInv W) ≤ log p ^ 21 ∨
        logarithmicRadical (jInv W / 1728) ≤ (23 / 24 + 1 / p) * ht (jInv W) + 50 * log p

def IsDiscrFinrankPrimeNeZeroPred2 : Prop :=
  ∀ (d : ℕ) (A : ℝ), ArtinGaloisNs1958 d (1 / 50) A → ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime → abelianHeightsDef_344 ≤ p → 2 * d + 1 < p →
      IsAbelianHeightsExistsPred46 W p → ht (jInv W) ≤ log p ^ 21 + 50 * |A| * (1 + log |(discr F : ℝ)|)

def FinrankPrimeStruct (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W →
    p.Prime → IsAbelianHeightsExistsPred46 W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (jInv W)) ^ γ

def IsDiscrFinrankPrimeNeZeroPred : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), FinrankPrimeStruct c γ → ArtinGaloisNs1958 d (1 / 50) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → IsAbelianHeightsExistsPred52 W → p.Prime → IsAbelianHeightsExistsPred46 W p →
        (p : ℝ) ≤ abelianHeightsDef_344 + 2 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 50 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def IsCoprimeSumExistsPred2 (n : ℕ) (κ : (Fin 3 → ℤ) → ℤ) : Prop :=
  (∀ v, κ v ^ 2 = if (6 : ℤ) ∣ ∑ i, v i ∧ v ⬝ᵥ v ≡ 2 * n [ZMOD 48] then 1 else 0) ∧
  (∀ v w, κ (v + 24 • w) = κ v) ∧ ∀ t : ℤ, IsCoprime t 6 → ∃ c : ℂ, ∀ x : Fin 3 → ℤ,
    ∑ y : Fin 3 → Fin 24, (κ fun i => (y i : ℕ)) *
      Complex.exp (-2 * π * Complex.I * t * (x ⬝ᵥ fun i => ((y i : ℕ) : ℤ) : ℤ) / 24) = c * κ x

def IsPrimeZmodDvdPred (p n s k : ℕ) : Prop :=
  (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) ∧ 8 ∣ n + p ∧
    (p % 3 = 2 ∧ s = 1 ∧ k = 2 ∨ p % 3 = 1 ∧ s = 17 ∧ k = 10)

variable {p : ℕ} [Fact p.Prime]

noncomputable def matrixDef_484 (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  ∑' v : Fin 3 → ℤ, if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

noncomputable def contDef_28 (κ : (Fin 3 → ℤ) → ℤ) (s : ℕ) (τ : ℍ) (x : Fin 3 → ZMod p) : ℂ :=
  matrixDef_484 κ τ x * ModularForm.eta τ ^ s

noncomputable def primeZmodZmodDef_2 (t : ZMod p) : ℂ := ZMod.stdAddChar ((48 : ZMod p)⁻¹ * t)

noncomputable def matrixZmodPrimeDef (p : ℕ) [Fact p.Prime] : Subring ℂ :=
  Subring.closure {(ZMod.stdAddChar (1 : ZMod p) : ℂ)}

def IsMatrixZmodMatrixExistsPred2 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) : Prop :=
  (∀ g, ρ g * (ρ g)ᴴ = 1) ∧ (∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ matrixZmodPrimeDef p) ∧
  (∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → ∃ c : ℂ, ∀ x y,
    ρ g x y = c * primeZmodZmodDef_2 ((g 0 0 * x ^ 2 - 2 * x * y + g 1 1 * y ^ 2) / g 1 0)) ∧
  ∀ g : SL(2, ZMod p), g 1 0 = 0 → ∃ c : ℂ, (g 0 0 = 1 → c = 1) ∧ ∀ x y,
    ρ g x y = if y = g 0 0 * x then c * primeZmodZmodDef_2 (g 0 0 * g 0 1 * x ^ 2) else 0

noncomputable def matrixZmodDef_28 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) : ℂ := ∑ y : Fin 3 → ZMod p, (∏ i, ρ g (x i) (y i)) * φ y

noncomputable def matrixZmodMatrixDef_20 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) : Finset SL(2, ZMod p) :=
  Finset.univ.filter fun g => g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)

noncomputable def zmodMatrixZmodDef_8 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) : (Fin 3 → ZMod p) → ℂ :=
  ∑ g ∈ matrixZmodMatrixDef_20 J, matrixZmodDef_28 ρ g φ

def IsAbelianHeightsNeZeroPred52 (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) : Prop :=
  μ ≠ 0 ∧ c₄ = μ ^ 4 * ModularForm.E₄ τ ∧ c₆ = μ ^ 6 * ModularForm.E₆ τ

end Corollaries
