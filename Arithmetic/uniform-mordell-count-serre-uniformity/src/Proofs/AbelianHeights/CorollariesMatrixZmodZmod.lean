module
public import Proofs.AbelianHeights.CorollariesDetPrimeZmod

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical

noncomputable def matrixZmodZmodDef_12 (L : PeriodPair) (p : ℕ) (a : Fin 2 → ZMod p) : ℂ :=
  (((a 0).val : ℂ) * L.ω₁ + ((a 1).val : ℂ) * L.ω₂) / p

def IsAbelianHeightsNeZeroPred12 : Prop :=
  ∀ (τ : ℍ) (μ : ℂ) (L : PeriodPair), μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    L.g₂ = μ ^ 4 * ModularForm.E₄ τ / 12 ∧ L.g₃ = μ ^ 6 * ModularForm.E₆ τ / 216

def IsPrimeProdZmodNeZeroPred : Prop :=
  ∀ (W : WeierstrassCurve ℂ) (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (a : Fin 2 → ZMod p) (X : ℕ → ℂ), 3 ≤ p → IsAbelianHeightsNeZeroPred52 W.c₄ W.c₆ τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → a ≠ 0 →
    (∀ k ∈ Finset.Ico 1 p, X k = L.weierstrassP (matrixZmodZmodDef_12 L p (k • a)) - W.b₂ / 12) →
      (∏ k ∈ Finset.Ico 1 p, twoCubic W (X k)) ^ 2 / W.Δ ^ (p - 1) = discrZmodZmodDef τ a

def IsAbelianHeightsEqPred22 : Prop := IsDerivCardProdExistsPred → IsAbelianHeightsNeZeroPred12 → IsPrimeProdZmodNeZeroPred

def PrimeStruct14 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (L : PeriodPair), W.Δ ≠ 0 → 3 ≤ p →
    IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → L.ω₁ = 2 * π / μ * τ →
    L.ω₂ = 2 * π / μ → ∃ e, IsInjZmodEqZeroPred W p e ∧ ∀ a, a ≠ 0 →
      ι ((e a).xRep 0) = L.weierstrassP (matrixZmodZmodDef_12 L p a) - ι (algebraMap F _ W.b₂) / 12 ∧
        L.derivWeierstrassP (matrixZmodZmodDef_12 L p a) ≠ 0

def IsAbelianHeightsEqPred338 : Prop := PrimeProdZmodStruct → IsSurjIffPred2 → IsAbelianHeightsNeZeroPred12 → PrimeStruct14

def AbelianHeightsStruct204 : Prop :=
  ∀ (K : Type) [Field K] (ι : K →+* ℂ) (σ : K ≃+* K), ∃ σ' : ℂ ≃+* ℂ, ∀ x, σ' (ι x) = ι (σ x)

def AbelianHeightsStruct138 : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (ι : K →+* ℂ) (w : ℂ) (S : Finset ℂ),
    (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ w ∈ S) → ∃ y, ι y = w

def IsAbelianHeightsEqPred490 : Prop := AbelianHeightsStruct204 → AbelianHeightsStruct138

def CoreArithmeticNs3986 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ),
    20 ≤ p → IsPrimeZmodDvdPred p n s k → IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ →
      ∃ g : (Fin 3 → ZMod p) → ModularForm (Gamma p) k, (∀ x τ, g x τ = contDef_28 κ s τ x) ∧
        ∀ x m, ∃ c : ℤ, (qExpansion p (g x)).coeff m = c

def IsCoreArithmeticEqPred660 : Prop := IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986

def IsPrimeSumZmodNeZeroPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (μ : ℂ) (L : PeriodPair)
    (g₃ : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3) (h_step_hyp_45706 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5),
    3 ≤ p → μ ≠ 0 → L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ →
    (∀ a τ', (2 * π * Complex.I) ^ 3 * g₃ a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 3 v τ' else 0) →
    (∀ a τ', (2 * π * Complex.I) ^ 5 * h_step_hyp_45706 a τ' = ∑' v : Fin 2 → ℤ,
      if (fun i => (v i : ZMod p)) = a then EisensteinSeries.eisSummand 5 v τ' else 0) →
      (∀ a (γ : SL(2, ℤ)), (g₃ a : ℍ → ℂ) ∣[(3 : ℤ)] γ =
        g₃ (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      (∀ a (γ : SL(2, ℤ)), (h_step_hyp_45706 a : ℍ → ℂ) ∣[(5 : ℤ)] γ =
        h_step_hyp_45706 (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1)) ∧
      ∀ a, a ≠ 0 →
        L.derivWeierstrassP (matrixZmodZmodDef_12 L p a) = 2 * Complex.I * p ^ 3 * μ ^ 3 * g₃ a τ ∧
          L.weierstrassP (matrixZmodZmodDef_12 L p a) * g₃ a τ = -(p ^ 2 * μ ^ 2 * h_step_hyp_45706 a τ)

def MatrixPrimeZmodStruct6 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ), W.Δ ≠ 0 → 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ →
      ∃ (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (f : (Fin 3 → ZMod p) → AlgebraicClosure F)
        (ζ : AlgebraicClosure F), IsInjZmodEqZeroPred W p e ∧ (∀ x, ι (f x) = μ ^ k * contDef_28 κ s τ x) ∧
        ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
          σ ζ = ζ ^ t.val ∧ (∀ a, schemesCurvesDef_452 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
          ∀ x, ι (σ (f x)) = matrixZmodDef_28 ρ g (fun y => ι (f y)) x) ∧
        ∀ L : PeriodPair, L.ω₁ = 2 * π / μ * τ → L.ω₂ = 2 * π / μ → ∀ a, a ≠ 0 →
          ι ((e a).xRep 0) = L.weierstrassP (matrixZmodZmodDef_12 L p a) - ι (algebraMap F _ W.b₂) / 12

def IsAbelianHeightsEqPred724 : Prop :=
  IsSubmoduleCoeffAbsExistsPred → IsPrimeCoeffSumExistsPred → IsMatrixPrimeZmodExistsPred6 → CoreArithmeticNs3986 → PrimeStruct14 →
    AbelianHeightsStruct204 → AbelianHeightsStruct138 → IsPrimeSumZmodNeZeroPred → MatrixPrimeZmodStruct6

def IsAbelianHeightsEqPred1038 : Prop :=
  IsSubmoduleCoeffAbsExistsPred → IsPrimeCoeffSumExistsPred → IsMatrixPrimeZmodExistsPred6 → IsSurjIffPred2 → PrimeProdZmodStruct → MatrixPrimeZmodStruct6

def IsAbelianHeightsEqPred1002 : Prop :=
  MatrixPrimeZmodStruct6 → IsPrimeProdZmodNeZeroPred → MatrixPrimeZmodStruct20

def IsAbelianHeightsEqPred402 : Prop := MatrixPrimeZmodStruct6 → MatrixPrimeZmodStruct16

def IsAbelianHeightsEqPred42 : Prop :=
  IsAbelianHeightsEqPred1038 → IsAbelianHeightsEqPred22 → IsAbelianHeightsNeZeroPred12 → IsAbelianHeightsEqPred1002 →
    IsAbelianHeightsEqPred512

end Corollaries
