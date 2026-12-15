module
public import Proofs.AbelianHeights.PolynomialRingsNs524SumNeZero
public import Proofs.AbelianHeights.CorollariesSumNeZero

@[expose] public section

namespace Corollaries.PolynomialRingsNs524

open AbcStatement MvPolynomial Module

def MvpolyPolyStruct66 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (ψ : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] K),
    IsMvpolyPolyPropPred226 ⊥ ψ → ∃ deriv_sum_eq_of_coeff_lem : Basis (Fin 2) K (Derivation ℚ K K),
      ∀ a b, deriv_sum_eq_of_coeff_lem a (ψ (X b)) = if a = b then 1 else 0

def IsPolynomialRingsEqPred1132 : Prop :=
  IsAbelianHeightsExistsPred76 → AbelianHeightsStruct58 → IsMvpolyPolyIdealEqPred12 →
    MvpolyPolyStruct66

def IsSumProdNeZeroPred2 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → (∀ i, ∑ k, (l i k : Q.K) * Q.x k ≠ 0) →
    ∀ u : Fin Q.n → Fin q × Fin q, Q.IsSumProdExistsPred2 1 0 (Q.matrixDetDef_90 fun a =>
      (∑ k, (l (u a).1 k : Q.K) * Q.x k) / ∑ k, (l (u a).2 k : Q.K) * Q.x k)

def IsLogSumProdNeZeroPred2 : Prop :=
  ∀ (Q : Pair) (q : ℕ) (l : Fin q → Fin (Q.M + 1) → ℤ) (y : Fin (Q.M + 1) → ℤ),
    (∀ j, Q.g j = ∏ i, ∑ k, C (l i k) * X k) → Nonempty (Fin Q.r) → y 0 ≠ 0 →
    Finset.univ.gcd y = 1 → (∀ i, ∑ k, l i k * y k ≠ 0) →
    Q.IsPrimeSpectrumIdealNormIdealLtPred4 (fun k => (y k : ℚ) / y 0) ≤ Real.log (naturalRadical (∏ i, ∑ k, l i k * y k).natAbs)

def PolynomialRingsStruct426 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (s t : K) (deriv_sum_eq_of_coeff_lem : Basis (Fin 2) K (Derivation ℚ K K)),
    (∀ a, deriv_sum_eq_of_coeff_lem a s = if a = 0 then 1 else 0) → (∀ a, deriv_sum_eq_of_coeff_lem a t = if a = 1 then 1 else 0) →
    ∀ a b c : Fin 3 → ℤ, (a 0 + a 1 * s + a 2 * t : K) ≠ 0 → (b 0 + b 1 * s + b 2 * t : K) ≠ 0 →
      (c 0 + c 1 * s + c 2 * t : K) ≠ 0 →
      abelianHeightsDef_496 deriv_sum_eq_of_coeff_lem ![(b 0 + b 1 * s + b 2 * t : K) / (a 0 + a 1 * s + a 2 * t),
          (c 0 + c 1 * s + c 2 * t : K) / (a 0 + a 1 * s + a 2 * t)] id =
        ((Matrix.of ![a, b, c]).det : K) /
          ((a 0 + a 1 * s + a 2 * t) * (b 0 + b 1 * s + b 2 * t) * (c 0 + c 1 * s + c 2 * t))

def IsMvpolyPolyExistsPred2 : Prop :=
  ∀ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 → ∃ (H : MvPolynomial (Fin 3) ℤ) (e : ℕ), H ≠ 0 ∧
    H.IsHomogeneous e ∧ ∀ x : Fin 3 → ℤ, x 0 ≠ 0 → eval x H ≠ 0 →
      eval ![(x 1 : ℚ) / x 0, (x 2 : ℚ) / x 0] G ≠ 0

def IsPolynomialRingsEqPred676 : Prop :=
  IsMvpolyPolyIdealExistsPred26 → IsMvpolyPolyIdealEqPred12 → IsMvpolyPolyIdealExistsPred122 → MvpolyPolyStruct66 →
    IsSumProdNeZeroPred2 → IsLogSumProdNeZeroPred2 → PolynomialRingsStruct426 → IsMvpolyPolyExistsPred2 →
    AbelianHeightsNs338.LogHeightStruct8 → AbelianHeightsNs338.IsAbelianHeightsEqPred970

end Corollaries.PolynomialRingsNs524
