import Mathlib
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.ArtinGalois.MRingMatrix336
import Proofs.PolynomialRings.EPolynomialRingsLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.M

open MvPolynomial AbelianHeightsNs446.E AbelianHeightsNs446.G

noncomputable section

def IsPolynomialRingsEqZeroPred16 : Prop := ∀ (k : Fin 3) (j : ℕ), (matrixMatrixAbsDef_2 j).map (V ℚ k) = 0

def IsDerivEqPred6 : Prop := ∀ b : LinearRecurrenceStruct16 ℚ,
  coeffDef_10 (D ℚ) (matrixAbsDef_14 b) = PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ) (matrixAbsDef_14 b) ∧
    PowerSeries.derivative (R := LinearRecurrenceStruct16 ℚ) (matrixAbsDef_14 b) = matrixAbsDef_14 (D ℚ b)

def IsDetNeZeroPred6 : Prop :=
  ∀ (ackermannBound K : Type) [Field ackermannBound] [Field K] [Algebra ackermannBound K] (mvpoly_poly_det_exists_lem_2 : Derivation ackermannBound K K) (l l' : K)
    (n n' : Fin 3 → K), (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).det ≠ 0 →
    (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).det • matrixDef_160 mvpoly_poly_det_exists_lem_2 l' (matrixDef_160 mvpoly_poly_det_exists_lem_2 l' (matrixDef_160 mvpoly_poly_det_exists_lem_2 l' n')) =
      (matrixDef_324 mvpoly_poly_det_exists_lem_2 l' n').mulVec ((matrixDef_324 mvpoly_poly_det_exists_lem_2 l n).adjugate.mulVec (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l (matrixDef_160 mvpoly_poly_det_exists_lem_2 l n)))) →
    (matrixDef_324 mvpoly_poly_det_exists_lem_2 l' n' * (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n)⁻¹).map mvpoly_poly_det_exists_lem_2 =
      mvpoly_poly_det_exists_lem_2 l' • (matrixDef_876 l' * (matrixDef_324 mvpoly_poly_det_exists_lem_2 l' n' * (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n)⁻¹)) -
        mvpoly_poly_det_exists_lem_2 l • ((matrixDef_324 mvpoly_poly_det_exists_lem_2 l' n' * (matrixDef_324 mvpoly_poly_det_exists_lem_2 l n)⁻¹) * matrixDef_876 l)

def PolynomialRingsStruct72 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K),
    aeval y (MatrixLinearNs90 ℤ) ≠ 0 → ∃! n : Fin 3 → K, IsSumEqPred14 d y n

def MvpolyPolyStruct414 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (x : Fin 10 → F) (z δ : ℕ) (ξ : Fin 10 → F)
    (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ) (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378]
    (η : Fin 10 → MvpolyPolyStruct378) (d : Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378) (i : Fin 10),
    1024 ≤ δ → IsMvpolyPolyPropPred234 x z δ ξ lam mu m → IsMvpolyPolyPropPred194 z δ ξ m η → sumDef_606 z lam m η ≠ 0 →
    i.val < z → TorusFourierNs6 z η d i →
      (∀ n : Fin 3 → MvpolyPolyStruct378, IsSumEqPred14 d (mvpolyPolyMvpolyDef_70 lam η) n → ∀ k, n k ∈ MatrixLinearNs718 z δ lam m η 1) ∧
        ∀ n' : Fin 3 → MvpolyPolyStruct378, IsSumEqPred14 d (mvpolyPolyMvpolyDef_294 lam η) n' → ∀ k, n' k ∈ MatrixLinearNs718 z δ lam m η 1

def MatrixLinearNs2616 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), CoreArithmeticNs3170 y → CoreArithmeticNs3170 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m →
    ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378),
    IsMvpolyPolyPropPred194 z δ ξ m η → aeval (mvpolyPolyMvpolyDef_70 lam η) (abelianHeightsDef_526 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (mvpolyPolyMvpolyDef_70 lam η 0) ≠ 0 →
    (∀ i : Fin 10, i.val < z → IsSumEqPred14 (d i) (mvpolyPolyMvpolyDef_70 lam η) 0) →
      AbelianHeightsNs446.Core.MatrixLinearNs1300 y (δ ^ 14)

def MatrixLinearNs228 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (y q : Fin 5 → F), CoreArithmeticNs3170 y → CoreArithmeticNs3170 q → q 0 - y 0 ≠ 0 →
    ∀ (z δ : ℕ) (ξ : Fin 10 → F) (lam mu m : Fin 10 → MvPolynomial (Fin 10) ℤ),
    1024 ≤ δ → 1 ≤ z → IsMvpolyPolyPropPred234 (mvpolyPolyDef_302 y q) z δ ξ lam mu m →
    ∀ (MvpolyPolyStruct378 : Type) [Field MvpolyPolyStruct378] [CharZero MvpolyPolyStruct378] (η : Fin 10 → MvpolyPolyStruct378) (d : Fin 10 → Derivation ℚ MvpolyPolyStruct378 MvpolyPolyStruct378),
    IsMvpolyPolyPropPred194 z δ ξ m η → aeval (mvpolyPolyMvpolyDef_70 lam η) (abelianHeightsDef_526 ℤ) = 0 ∧ aeval (mvpolyPolyMvpolyDef_294 lam η) (abelianHeightsDef_526 ℤ) = 0 →
    (∀ i : Fin 10, i.val < z → TorusFourierNs6 z η (d i) i) →
    ∀ w : Fin 10, w.val + 1 = z → d w (mvpolyPolyMvpolyDef_70 lam η 0) ≠ 0 →
    ∀ i : Fin 10, i.val < z → ∀ n n' : Fin 3 → MvpolyPolyStruct378,
    IsSumEqPred14 (d i) (mvpolyPolyMvpolyDef_70 lam η) n → IsSumEqPred14 (d i) (mvpolyPolyMvpolyDef_294 lam η) n' → n ≠ 0 →
    ∀ (nu : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), IsWittSubspacePropPred56 (κ := IsMvpolyPolyAbsLtPred2 z η) (η w) nu π →
    0 < nu (mvpolyPolyMvpolyDef_136 lam η) →
      ∃ i' ∈ ({2, 3, 4} : Finset (Fin 5)),
        nu (aeval η (bind₁ lam (mvpolyPolySumDef_6 (polynomialRingsDef_702 δ) i')) / ((polynomialRingsDef_702 δ).factorial : MvpolyPolyStruct378)) ≤
          (((polynomialRingsDef_702 δ : ℕ) : ℤ) : WithTop ℤ)

end

end AbelianHeightsNs446.M
