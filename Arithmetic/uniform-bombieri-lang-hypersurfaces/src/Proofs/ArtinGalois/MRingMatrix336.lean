import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M

open MvPolynomial

noncomputable section

def matrixDef_336 {R : Type*} [CommRing R] (a c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![0, 2 * a, 0; -c, 0, a; 0, -2 * c, 0]

section Ring

variable (k : Type*) [CommRing k]

def matrixDef_280 : Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 k) := matrixDef_336 (abelianHeightsDef_204 k) (abelianHeightsDef_244 k)

def V : Fin 3 → Derivation k (LinearRecurrenceStruct16 k) (LinearRecurrenceStruct16 k) := ![e k, h k, artin_galois_prop_of_ideal_lem_22 k]

def matrixDef_650 : Fin 3 → Fin 5 := ![2, 3, 4]

def matrixDef_416 : Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 k) := Matrix.of fun m i => V k m (X (matrixDef_650 i))

end Ring

def coeffDef_10 (δ : Derivation ℚ (LinearRecurrenceStruct16 ℚ) (LinearRecurrenceStruct16 ℚ)) (u : PowerSeries (LinearRecurrenceStruct16 ℚ)) : PowerSeries (LinearRecurrenceStruct16 ℚ) :=
  PowerSeries.mk fun j => δ (PowerSeries.coeff j u)

def matrixAbsDef_14 (b : LinearRecurrenceStruct16 ℚ) : PowerSeries (LinearRecurrenceStruct16 ℚ) :=
  PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • ((D ℚ)^[j] b)

noncomputable def matrixMatrixAbsDef_2 : ℕ → Matrix (Fin 3) (Fin 3) (LinearRecurrenceStruct16 ℚ)
  | 0 => 1
  | j + 1 => (matrixMatrixAbsDef_2 j).map (D ℚ) + matrixMatrixAbsDef_2 j * matrixDef_280 ℚ

def ArtinGaloisNs2456 : Matrix (Fin 3) (Fin 3) (PowerSeries (LinearRecurrenceStruct16 ℚ)) :=
  Matrix.of fun m k => PowerSeries.mk fun j => ((j.factorial : ℚ)⁻¹) • matrixMatrixAbsDef_2 j m k

def IsComplexAnalyticLtPred : Prop := ∀ (k : Type) [CommRing k] (b : LinearRecurrenceStruct16 k), D k (e k b) - e k (D k b) = abelianHeightsDef_244 k * h k b

def IsComplexAnalyticExistsPred36 : Prop := ∀ (k : Type) [CommRing k] (b : LinearRecurrenceStruct16 k),
  D k (h k b) - h k (D k b) = -2 * abelianHeightsDef_204 k * e k b + 2 * abelianHeightsDef_244 k * artin_galois_prop_of_ideal_lem_22 k b

def IsDetExistsPred18 : Prop := ∀ (k : Type) [CommRing k] (b : LinearRecurrenceStruct16 k), D k (artin_galois_prop_of_ideal_lem_22 k b) - artin_galois_prop_of_ideal_lem_22 k (D k b) = -(abelianHeightsDef_204 k * h k b)

def IsDetExistsPred30 : Prop := ∀ (k : Type) [CommRing k], (matrixDef_416 k).det = 24 * MatrixLinearNs90 k

def IsDetExistsPred4 : Prop := ∀ (k : Type) [CommRing k], D k (abelianHeightsDef_526 k) = -2 * abelianHeightsDef_204 k * (2 * abelianHeightsDef_498 k - 1) * abelianHeightsDef_526 k

def IsDerivEqPred12 : Prop :=
  ArtinGaloisNs2456.map (PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ)) =
    ArtinGaloisNs2456.map (coeffDef_10 (D ℚ)) + ArtinGaloisNs2456 * (matrixDef_280 ℚ).map (PowerSeries.C (R := LinearRecurrenceStruct16 ℚ))

def IsDerivEqPred2 : Prop := ArtinGaloisNs2456.map (PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ)) = (matrixDef_280 ℚ).map matrixAbsDef_14 * ArtinGaloisNs2456

def IsSumEqPred32 : Prop := ∀ (k : Fin 3) (b : LinearRecurrenceStruct16 ℚ),
  coeffDef_10 (V ℚ k) (matrixAbsDef_14 b) = ∑ m : Fin 3, ArtinGaloisNs2456 m k * matrixAbsDef_14 (V ℚ m b)

def IsCoeffEqZeroPred8 : Prop :=
  PowerSeries.coeff 0 (ArtinGaloisNs2456 0 2) = 0 ∧ PowerSeries.coeff 1 (ArtinGaloisNs2456 0 2) = 0 ∧
    PowerSeries.coeff 2 (ArtinGaloisNs2456 0 2) = abelianHeightsDef_204 ℚ ^ 2

def MatrixLinearNs328 : Prop := IsComplexAnalyticLtPred ∧ IsComplexAnalyticExistsPred36 ∧ IsDetExistsPred18 ∧ IsDetExistsPred30 ∧ IsDetExistsPred4 ∧ IsDerivEqPred12 ∧ IsDerivEqPred2 ∧ IsSumEqPred32 ∧ IsCoeffEqZeroPred8

section MatrixLinearNs708

variable {ackermannBound K : Type*} [Field ackermannBound] [Field K] [Algebra ackermannBound K]

def matrixDef_876 (l : K) : Matrix (Fin 3) (Fin 3) K := matrixDef_336 (AbelianHeightsNs446.a l) (1 / 2)

def MatrixLinearNs708 (s : K) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) : Prop :=
  Transcendental ackermannBound s ∧ Module.Finite (IntermediateField.adjoin ackermannBound {s}) K ∧
    mvpoly_poly_det_exists_lem_2 l ≠ 0 ∧ l ≠ 0 ∧ l ≠ 1

def matrixDef_160 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) : Fin 3 → K :=
  fun i => mvpoly_poly_det_exists_lem_2 (n i) - mvpoly_poly_det_exists_lem_2 l * Matrix.mulVec (matrixDef_876 l) n i

def matrixDef_324 (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K) (n : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of fun i j => (![n, matrixDef_160 mvpoly_poly_det_exists_lem_2 l n, matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n)] : Fin 3 → Fin 3 → K) j i

def IsSumEqPred14 (d : Derivation ackermannBound K K) (y : Fin 5 → K) (n : Fin 3 → K) : Prop :=
  ∀ i : Fin 3, d (y (matrixDef_650 i)) =
    d (y 0) * aeval y (D ℤ (X (matrixDef_650 i))) + ∑ m : Fin 3, n m * aeval y (V ℤ m (X (matrixDef_650 i)))

end MatrixLinearNs708

def CoreArithmeticNs180 : Prop :=
  ∀ (ackermannBound K : Type) [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K]
    (s : K) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l l' : K), MatrixLinearNs708 s mvpoly_poly_det_exists_lem_2 l → l' ≠ 0 → l' ≠ 1 →
    ∀ Ψ : Matrix (Fin 3) (Fin 3) K,
      Ψ.map mvpoly_poly_det_exists_lem_2 = mvpoly_poly_det_exists_lem_2 l' • (matrixDef_876 l' * Ψ) - mvpoly_poly_det_exists_lem_2 l • (Ψ * matrixDef_876 l) → Ψ 0 2 = 0

def LinearRecurrenceNs110 : Prop :=
  ∀ (ackermannBound K : Type) [Field ackermannBound] [CharZero ackermannBound] [Field K] [Algebra ackermannBound K]
    (s : K) (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l : K), MatrixLinearNs708 s mvpoly_poly_det_exists_lem_2 l →
    ∀ n : Fin 3 → K, n ≠ 0 → (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).det ≠ 0

end

end AbelianHeightsNs446.M
