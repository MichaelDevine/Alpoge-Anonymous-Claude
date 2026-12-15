module
public import Proofs.AbelianHeights.CorollariesMatrixSumZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def IsMatrixHasSumPrimeExistsPred : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (S : Finset SL(2, ZMod p))
    (γ : SL(2, ZMod p)), IsMatrixPrimeZmodExistsPred6 → 20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ →
    IsMatrixZmodMatrixExistsPred2 ρ → ∃ c : ℕ → (Fin 3 → ZMod p) → ℂ,
      (∀ (τ : ℍ) x, HasSum (fun m => c m x * Function.Periodic.qParam p τ ^ m)
        (∑ h ∈ S, matrixZmodDef_28 ρ (h * γ) (contDef_28 κ s τ) x)) ∧
      (∀ m x, (p : ℂ) ^ 6 * c m x ∈ matrixZmodPrimeDef p) ∧
      (∀ m x, m < (n + p * s) / 24 → c m x = 0) ∧
      ∀ x, c ((n + p * s) / 24) x =
        ∑ h ∈ S, matrixZmodDef_28 ρ (h * γ) (fun y => (matrixSumZmodDef_2 n κ y : ℂ)) x

def IsHasSumExistsPred : Prop :=
  ∀ (N : ℕ) (k : ℤ) (f : SL(2, ℤ) → ℍ → ℂ) (c : SL(2, ℤ) → ℕ → ℂ), 1 ≤ N →
    (∀ γ (τ : ℍ), HasSum (fun m => c γ m * Function.Periodic.qParam N τ ^ m) (f γ τ)) →
    (∀ γ δ : SL(2, ℤ), f γ ∣[k] δ = f (γ * δ)) → (∀ γ ∈ CongruenceSubgroup.Gamma N, f γ = f 1) →
    ∃ g : ModularForm (CongruenceSubgroup.Gamma N) k, ⇑g = f 1 ∧ ∀ γ : SL(2, ℤ),
      AnalyticAt ℂ (cuspFunction N ((g : ℍ → ℂ) ∣[k] γ)) 0 ∧
        qExpansion N ((g : ℍ → ℂ) ∣[k] γ) = PowerSeries.mk (c γ)

def PrimeSpectrumValStruct4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (φ : F →+* ℂ) (w : HeightOneSpectrum (𝓞 F)) (M : ℕ),
    1 ≤ M → ∃ (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v ∧
      (∀ a : F, φ a ∈ L) ∧ (∀ z : ℂ, z ^ M = 1 → z ∈ L) ∧
      (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) ∧
      ∀ (a : F) (b : L), (b : ℂ) = φ a →
        (1 < w.valuation F a → 1 < v b) ∧ (w.valuation F a = 1 → v b = 1)

def CardSumStruct18 : Prop :=
  ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (ι X : Type) [Fintype ι] [Fintype X]
    (u : ι → X → L) (M : ℕ) (ζ : L), IsNonarchimedean v → IsPrimitiveRoot ζ M → v M = 1 →
    Fintype.card ι * Fintype.card X < M → (∀ i x, v (u i x) ≤ 1) → (∀ i, ∃ x, v (u i x) = 1) →
    ∃ e : X → ℕ, ∀ i, v (∑ x, ζ ^ e x * u i x) = 1

def IsPrimeIffPred12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Subfield ℂ) (v : AbsoluteValue L ℝ), IsNonarchimedean v →
    (∀ b : matrixZmodPrimeDef p, (b : ℂ) ∈ L) → (∀ b : L, IsIntegral ℤ (b : ℂ) → v b ≤ 1) →
    ∃ (K : Type) (_ : Field K) (χ : matrixZmodPrimeDef p →+* K), ∀ (b : matrixZmodPrimeDef p) (c : L),
      (b : ℂ) = c → (χ b = 0 ↔ v c < 1)

def IsAbelianHeightsEqPred26 : Prop :=
  IsMatrixHasSumPrimeExistsPred → IsHasSumExistsPred → PrimeSpectrumValStruct4 → CardSumStruct18 → IsPrimeIffPred12 →
    IsAbelianHeightsEqPred344

end Corollaries
