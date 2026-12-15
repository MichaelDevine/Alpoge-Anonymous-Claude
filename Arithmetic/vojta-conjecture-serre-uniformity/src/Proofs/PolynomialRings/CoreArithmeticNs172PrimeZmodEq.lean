module
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.AbelianHeights.CoreArithmeticNs172DiscrFinrankPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def IsPrimeZmodEqPred4 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = absZmodDef_24 k p v τ

def IsPrimeZmodExistsPred2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p v τ) β

def IsPrimeZmodNeZeroPred2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (zmodDef_408 p) = zmodDef_408 p ^ s.val →
    PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p v τ) β →
    PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def IsPrimeZmodEqPred12 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    absZmodDef_24 0 p v τ ^ 2 = (discrMatrixDef τ - 1728) * absZmodDef_24 1 p v τ ∧
      absZmodDef_24 0 p v τ ^ 3 = discrMatrixDef τ * (discrMatrixDef τ - 1728) * absZmodDef_24 2 p v τ

def IsPrimeZmodExistsPred22 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, zmodZmodDef_50 p a τ ≠ zmodZmodDef_50 p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ matrixZmodPrimeDef p ∧ β' n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m * zmodDef_236 p a b τ) β ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m / zmodDef_236 p a b τ) β'

def IsMatrixPrimeCardExistsPred : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → IsMatrixPropPred μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def IsMvpolyPolyPrimeExistsPred6 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvpolyPolyZmodDef k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyPolyZmodDef k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ matrixZmodPrimeDef p, β n = l * c) ∧
      PolynomialRingsNs2194 p A (fun τ => (mvpolyPolyZmodDef k p l (g • τ)).coeff m) β

def IsPrimeZmodEqPred10 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodZmodDef_50 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * zmodZmodDef_50 p v τ

def IsPrimeZmodExistsPred10 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 0 p * absZmodDef_24 0 p ![s, -1] τ) β →
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 0 p * absZmodDef_24 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zmodDef_408 p ^ s.val - zmodDef_408 p ^ s'.val)

end Corollaries.CoreArithmeticNs172
