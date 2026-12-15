import Proofs.WittSubspace.WittSubspaceNs334SumPrime2

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def matrixDef_622 {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k) (v : Fin k) (p : ℤ × ℤ) : ℤ :=
  E.submoduleZmodDef_2 v 0 0 * p.1 + E.submoduleZmodDef_2 v 0 1 * p.2

def combinatorics_graph_le_lem_16 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg
      (S.map (matrixMatrixDef_262 A.F t)) +
    A.B.tau_2 t S

def IsCoprimeLePred4 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (p : ℤ × ℤ) (j : ℕ), IsCoprime p.1 p.2 →
      E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)) →
    j < 2 * E.PolynomialRingsNs1248 →
    combinatorics_graph_le_lem_16 A (E.polynomialRingsDef_1168 (j + 1)) (ConvexMeasureNs2026.matrixDef_770 p (j + 1)) ≤
      j * ht p * ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) + 3 * coreArithmeticDef_2634
          (4 * E.PolynomialRingsNs1248 + 1)

def IsCoprimeLePred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (p : ℤ × ℤ) {e : ℕ} (S : A.M.Sub (Fin e)), IsCoprime p.1 p.2 →
      A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg (S.map (matrixMatrixDef_262 A.F (ConvexMeasureNs2026.matrixDef_328 p.2 (-p.1) e))) ≤
        A.dg.deg S - ConvexMeasureNs826.matrixLinearDef_900 S * ht p + 2 * coreArithmeticDef_2634 (2 * e + 1)

def WittSubspaceNs240 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) (p : ℤ × ℤ) (v : Fin k) (e : ℕ),
    E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)) →
    (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * padicValInt ℓ (matrixDef_622 E v p) *
        ConvexMeasureNs826.matrixLinearDef_900 ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (ConvexMeasureNs2026.matrixDef_770 p e))) -
      A.B.primePrimeDef_26 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (ConvexMeasureNs2026.matrixDef_770 p e)))
        ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)) ≤
    (A.B.matrixMatrixPrimeDef ℓ (ConvexMeasureNs2026.matrixDef_770 p e) (E.polynomialRingsDef_1168 e)).toReal

def WittSubspaceNs1104 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes) (j : ℕ),
      IsCoprime p.1 p.2 →
    E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.polynomialRingsDef_1168 (j + 1)) - A.dg.deg (E.polynomialRingsDef_1168 j) + ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 j) * ht p - 2 * coreArithmeticDef_2634 (2 * j + 1) +
        (∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (matrixDef_622 E v p) * Real.log ℓ) *
          ConvexMeasureNs826.matrixLinearDef_900 ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j)) -
        ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * A.B.primePrimeDef_26 ℓ
            ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j))
          ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)) -
        combinatorics_graph_le_lem_16 A (E.polynomialRingsDef_1168 (j + 1)) (ConvexMeasureNs2026.matrixDef_770 p (j + 1)) ≤
      A.deg_ne_lem ((E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).step ((E.PolynomialRingsNs1248 : ℝ) - j))

def WittSubspaceNs560 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (p : ℤ × ℤ) (𝔓 : Fin k → Finset Nat.Primes),
      IsCoprime p.1 p.2 →
    E.MatrixLinearNs2764 ((p.1 : A.F), (p.2 : A.F)) → (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) →
    A.dg.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) + ht p * (norm_integral_eq_of_measurable_lem (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))) ^ 2 - E.PolynomialRingsNs1248 ^ 2) +
        (E.PolynomialRingsNs1248 + (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F))).integrable_integral_eq_of_tendsto_lem) *
          ∑ v, (E.R v - (E.z v).integrable_integral_eq_of_tendsto_lem) * ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (matrixDef_622 E v p) * Real.log ℓ -
        200 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.PolynomialRingsNs1248) ≤
      ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F)))
          ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ (matrixDef_622 E v p) : ℝ≥0) • E.z v)) -
        A.D (E.convex_measure_eq_lem_120 ((p.1 : A.F), (p.2 : A.F)))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
