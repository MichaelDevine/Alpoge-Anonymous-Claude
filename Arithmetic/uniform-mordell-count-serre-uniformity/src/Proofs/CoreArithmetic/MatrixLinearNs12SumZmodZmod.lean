module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Real Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable def sumZmodZmodDef_26 (M : ℕ) (r : ZMod M) (τ : ℂ) : ℂ :=
  ∑' m : ℤ, if (m : ZMod M) = r then Complex.exp (π * Complex.I * τ * m ^ 2 / M) else 0

def IsPrimeZmodLePred2 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => contDef_28 κ s τ x) ∣[(k : ℤ)] ModularGroup.T) τ = primeZmodZmodDef_2 (x ⬝ᵥ x) * contDef_28 κ s τ x

def IsHasSumPrimeNormExistsPred : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsCoprimeSumExistsPred2 n κ → ∀ x : Fin 3 → ZMod p, ∃ b : ℕ → ℤ,
      (∀ τ : ℍ, Summable (fun m => ‖(b m : ℂ) * Function.Periodic.qParam p τ ^ m‖) ∧
        HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
          (matrixDef_484 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def CoreArithmeticNs2096 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ ∀ q : ℂ, ‖q‖ < 1 →
    Summable (fun m => ‖(c m : ℂ) * q ^ m‖) ∧
      HasSum (fun m => (c m : ℂ) * q ^ m) (∏' m : ℕ, (1 - q ^ (m + 1)))

def IsHasSumPrimeSumExistsPred : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → ∀ x : Fin 3 → ZMod p, ∃ (a b : ℕ → ℤ), (∀ τ : ℍ,
      HasSum (fun m => (a m : ℂ) * Function.Periodic.qParam p τ ^ m) (contDef_28 κ s τ x) ∧
      HasSum (fun m => (b m : ℂ) * Function.Periodic.qParam p τ ^ m)
        (matrixDef_484 κ τ x / Function.Periodic.qParam (24 * p) τ ^ n)) ∧
      b 0 = ∑ᶠ (v : Fin 3 → ℤ) (_ : v ⬝ᵥ v = 2 * n ∧ (fun i => (v i : ZMod p)) = x), κ v

def IsMatrixNeZeroPred6 : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsCoprimeSumExistsPred2 n κ → ∃ (x : Fin 3 → ZMod p) (τ : ℍ), matrixDef_484 κ τ x ≠ 0

def CoreArithmeticNs2682 : Prop :=
  ∀ (M : ℕ) [NeZero M] (r : ZMod M) (τ : ℂ), 0 < τ.im →
    sumZmodZmodDef_26 M r (-1 / τ) = (-Complex.I * τ) ^ (1 / 2 : ℂ) / (Real.sqrt M : ℂ) *
      ∑ t : ZMod M, ZMod.stdAddChar (r * t) * sumZmodZmodDef_26 M t τ

def IsPrimeSumProdEqPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), (∀ v w, κ (v + 24 • w) = κ v) →
    ∀ (τ : ℍ) (x : Fin 3 → ZMod p), matrixDef_484 κ τ x = ∑ c : Fin 3 → ZMod (24 * p),
      if (fun i => ZMod.castHom (dvd_mul_left p 24) (ZMod p) (c i)) = x then
        κ (fun i => ((c i).val : ℤ)) * ∏ i, sumZmodZmodDef_26 (24 * p) (c i) τ else 0

def IsPrimeSumZmodExistsPred : Prop :=
  ∀ (p n : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ), 20 ≤ p → (n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) →
    IsCoprimeSumExistsPred2 n κ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      matrixDef_484 κ (ModularGroup.S • τ) x = C * (-Complex.I * τ) ^ (3 / 2 : ℂ) *
        ∑ y : Fin 3 → ZMod p, primeZmodZmodDef_2 (-2 * (x ⬝ᵥ y)) * matrixDef_484 κ τ y

def IsMatrixPrimeZmodExistsPred12 : Prop :=
  ∀ (p n s k : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ)
    (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ), 20 ≤ p → IsPrimeZmodDvdPred p n s k →
    IsCoprimeSumExistsPred2 n κ → IsMatrixZmodMatrixExistsPred2 ρ → ∃ C : ℂ, ∀ (τ : ℍ) (x : Fin 3 → ZMod p),
      ((fun τ => contDef_28 κ s τ x) ∣[(k : ℤ)] ModularGroup.S) τ =
        C * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S)
          (contDef_28 κ s τ) x

def IsMatrixPrimeZmodEqPred4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ), matrixZmodDef_28 ρ (g * h) φ = matrixZmodDef_28 ρ g (matrixZmodDef_28 ρ h φ)

def CoreArithmeticNs3916 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (F : (Fin 3 → ZMod p) → ℍ → ℂ) (C : ℂ), (∃ x τ, F x τ ≠ 0) →
    (∀ x τ, (F x ∣[k] ModularGroup.T) τ =
      matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.T) (fun y => F y τ) x) →
    (∀ x τ, (F x ∣[k] ModularGroup.S) τ =
      C * matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) ModularGroup.S) (fun y => F y τ) x) →
    ∀ (γ : SL(2, ℤ)) x τ, (F x ∣[k] γ) τ =
      matrixZmodDef_28 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

def IsCoreArithmeticEqPred2132 : Prop :=
  IsPrimeZmodLePred2 → IsMatrixPrimeZmodExistsPred12 → IsHasSumPrimeSumExistsPred → IsMatrixNeZeroPred6 → CoreArithmeticNs3916 → IsMatrixPrimeZmodExistsPred6

end Arithmetic2.Variants.MatrixLinearNs12
