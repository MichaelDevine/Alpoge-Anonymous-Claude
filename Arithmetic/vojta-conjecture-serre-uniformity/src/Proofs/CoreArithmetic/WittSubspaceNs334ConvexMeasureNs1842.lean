import Proofs.CoreArithmetic.WittSubspaceNs334SumPrime2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def ConvexMeasureNs1842 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y : A.M.F) (R : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg_ne_lem (y.step i)

def CoreArithmeticNs3648 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ), e ≤ 2 * E.PolynomialRingsNs1248 + 1 → 1 ≤ E.PolynomialRingsNs1248 →
    ∑ v, -A.D (E.z v) - 300 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ A.dg.deg (E.polynomialRingsDef_1168 e)

def IsCoreArithmeticLePred152 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg S + A.B.tau_2 (WittSubspaceNs806.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 e))) +
        A.dg.deg (S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 e))) + 2 * coreArithmeticDef_2634 (e + 1)

def CoreArithmeticNs1964 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg (S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e))) ≤ A.dg.deg S + 2 * coreArithmeticDef_2634 (2 * e + 1)

def CoreArithmeticNs1954 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k), E.MatrixLinearNs2764 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1)) + A.deg_ne_lem ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) +
        4 * coreArithmeticDef_2634 (2 * e + 2)

def CombinatoricsGraphNs806 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k), E.MatrixLinearNs2764 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, sumPrimeDef_2 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.convex_measure_eq_lem_120 (0, 1)) + 400 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
