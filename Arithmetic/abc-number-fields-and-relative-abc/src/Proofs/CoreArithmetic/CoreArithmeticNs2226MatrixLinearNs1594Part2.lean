import Proofs.CoreArithmetic.CoreArithmeticNs2226Matrix488Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2226CoreArithmeticNs606Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

def MatrixLinearNs1594 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) (q : ℕ), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S → q ≠ 0 → (∀ k i, (t k i).natAbs ≤ q) →
    A.dg.deg S - A.dg.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matrixMatrixDef_262 A.F t)) +
      A.B.tau_2 t S ≤ ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t)) * Real.log q + 2 * coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ)

def CoreArithmeticNs3968 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ), A.B.toConvexMeasureNs210.ConvexMeasureNs104 Λ →
    A.dg.deg (CoreArithmeticFieldNs48.matrix_linear_prop_lem_2 (matrixMatrixDef_262 A.F t) Λ) ≤
      A.dg.deg (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t)) + coreArithmeticDef_2634 (Fintype.card ι + Fintype.card κ)

def CoreArithmeticNs1182 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ)
    (Λ : A.M.Sub κ) (N : ℕ) (s : Finset Nat.Primes), A.B.toConvexMeasureNs210.ConvexMeasureNs104 Λ → 1 ≤ N → matrixMatrixDef_2 t ≤ N →
    A.dg.deg Λ - A.dg.deg (((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ).map (matrixMatrixDef_262 A.F (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t))) +
      ∑ ℓ ∈ s, Real.log ℓ * (A.B.matrixMatrixPrimeDef ℓ (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem t) ((⊤ : A.M.Sub ι).convex_measure_eq_lem_4092 Λ)).toReal -
      (Fintype.card κ * Real.log N + 3 * coreArithmeticDef_2634 (Fintype.card ι + 2 * Fintype.card κ)) ≤
      A.dg.deg (Λ.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t))

def ConvexMeasureNs132 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k), A.dg.deg (CoreArithmeticFieldNs48.lam E.z E.R) = ∑ v, -A.D (E.z v)

def IsLogPrimeSumLePred6 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) (s : Finset Nat.Primes), 1 ≤ E.PolynomialRingsNs1248 → e ≤ 2 * E.PolynomialRingsNs1248 + 1 →
    ∑ v, -A.D (E.z v) + ∑ P ∈ s, Real.log P * (A.B.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
      ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).toReal -
      90 * E.PolynomialRingsNs1248 ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ A.dg.deg (E.polynomialRingsDef_1168 e)

def IsCoreArithmeticEqZeroPred8 : Prop := ∀ (A : ConvexMeasureReductionNs) (S : A.M.Sub (Fin 0)), A.dg.deg S = 0

def CoreArithmeticNs2224 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (s : A.CoreArithmeticNs16), E.MatrixLinearNs2764 ((s : A.F), 1) → ∀ e : ℕ,
    A.dg.deg (coreArithmeticDef_2670 E s (e + 1)) ≤ A.dg.deg (coreArithmeticDef_2670 E s e) +
      A.deg_ne_lem ((E.polynomialRingsDef_1168 (e + 1)).map (matrixDef_770 ((s : A.F), 1) (e + 1))) + (e + 1) * Real.log 2

def CombinatoricsGraphNs706 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (s : A.CoreArithmeticNs16) (e : ℕ) (S : A.M.Sub (Fin e)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg S - e * (e * (Real.log 2 + logHeightFinrankDef_2 s) + finrankLogDef_16 A.F + Real.log (1 + e)) ≤
      A.dg.deg (S.map (matrixLinearDef_18 (matrixDef_736 (matrixDef_488 s) e)))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
