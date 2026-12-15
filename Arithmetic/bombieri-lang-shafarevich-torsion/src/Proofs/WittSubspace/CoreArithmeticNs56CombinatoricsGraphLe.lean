import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def combinatorics_graph_le_lem_16 (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (t : Matrix κ ι ℤ) : ℝ :=
  A.dg.deg S - A.dg.deg (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) - A.dg.deg (S.map (matrixMatrixDef_262 A.F t)) +
    A.B.tau_2 t S

def CoreArithmeticNs3466 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.IsPolynomialRingsExistsPred102 ℓ (⊤ : A.M.Sub ι) = (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o.pow ι ∧ A.B.IsPolynomialRingsExistsPred102 ℓ (⊥ : A.M.Sub ι) = ⊥ ∧
    A.B.IsPolynomialRingsExistsPred102 ℓ (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t) (⊥ : A.M.Sub κ)) = A.B.IsPolynomialRingsExistsPred102 ℓ S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥ ∧
    (A.B.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.B.IsPolynomialRingsExistsPred102 ℓ (S.map (matrixMatrixDef_262 A.F t))

def CoreArithmeticNs3654 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    A.B.matrixMatrixPrimeDef ℓ (s * t) S + A.B.matrixMatrixPrimeDef ℓ t (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) =
      A.B.matrixMatrixPrimeDef ℓ s (S.map (matrixMatrixDef_262 A.F t)) + A.B.matrixMatrixPrimeDef ℓ t S

def WittSubspaceNs236 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (q : ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι),
    q ≠ 0 → A.B.matrixMatrixPrimeDef ℓ (q • t) S =
      A.B.matrixMatrixPrimeDef ℓ t S + ENNReal.ofReal (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 (S.map (matrixMatrixDef_262 A.F t)))

def IsMatrixPrimeEqZeroPred : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (t : Matrix κ ι ℤ)
    (s : Matrix ι κ ℤ) (S : A.M.Sub ι), s * t = 1 → A.B.matrixMatrixPrimeDef ℓ t S = 0

def CoreArithmeticNs2648 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ) → A.B.matrixMatrixPrimeDef ℓ t S = A.B.matrixMatrixPrimeDef ℓ t' S

def CoreArithmeticNs3008 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι : Type} [Fintype ι], A.dg.deg (⊥ : A.M.Sub ι) = 0 ∧ A.dg.deg (⊤ : A.M.Sub ι) = 0

def CoreArithmeticNs3772 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    combinatorics_graph_le_lem_16 A S (s * t) + combinatorics_graph_le_lem_16 A (S ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (s * t)) (⊥ : A.M.Sub μ)) t =
      combinatorics_graph_le_lem_16 A S t + combinatorics_graph_le_lem_16 A (S.map (matrixMatrixDef_262 A.F t)) s

def CoreArithmeticNs2506 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (g : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (c : ℤ)
    (q : ℕ) (S : A.M.Sub ι), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S → c ≠ 0 → s * g = c • 1 → (∀ k i, (g k i).natAbs ≤ q) →
    combinatorics_graph_le_lem_16 A S g ≤ ConvexMeasureNs826.matrixLinearDef_900 S * Real.log q + matrixLogPrimeDef g

def MatrixLinearNs2576 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (X : A.M.Sub (ι ⊕ κ)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 X →
    combinatorics_graph_le_lem_16 A X (matrixDef_212 ι κ) ≤ Fintype.card (ι ⊕ κ) * Real.log 2

def IsLogAbsNeZeroPred2 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (K : A.M.Sub ι) (q : ℤ), A.B.toConvexMeasureNs210.ConvexMeasureNs104 K → q ≠ 0 →
    combinatorics_graph_le_lem_16 A K (q • matrixDef_774 κ ι) = ConvexMeasureNs826.matrixLinearDef_900 K * Real.log |(q : ℝ)|

def IsMatrixLePred14 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {ι κ : Type} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι ℤ) (S : A.M.Sub ι),
    S ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F t - matrixMatrixDef_262 A.F t') (⊥ : A.M.Sub κ) → combinatorics_graph_le_lem_16 A S t = combinatorics_graph_le_lem_16 A S t'

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226.CoreArithmeticNs56
