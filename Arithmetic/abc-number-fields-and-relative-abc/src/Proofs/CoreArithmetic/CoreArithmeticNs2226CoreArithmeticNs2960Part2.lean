import Proofs.CoreArithmetic.CoreArithmeticNs2226MatrixLinearNs1594Part2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
open PlacedTensorLiouville PlacedTensorLiouville.Heights NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

def CoreArithmeticNs2960 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (π : A.CoreArithmeticInjNs2),
    2 * H < (π.1 : ℕ) → (∃ E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k, C.E.ArtinGaloisNs1788 π E') ∧
      Function.Injective (fun v => (N v : ZMod π.1))

def CoreArithmeticOverNs : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (P : Nat.Primes) (s : Finset (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P))
    (E' : (A.CoreArithmeticNs16 →+* WittSubspaceNs46 P) → ConvexMeasureNs2026.Data2 (A.A₀.res P).M k) (e : ℕ), (∀ τ ∈ s, E.ArtinGaloisNs1788 ⟨P, τ⟩ (E' τ)) →
    (∀ τ ∈ s, ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((E' τ).polynomialRingsDef_1168 e)) ∧
    ∑ τ ∈ s, (ConvexMeasureNs826.matrixLinearDef_900 ((E' τ).polynomialRingsDef_1168 e) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 e)) ≤
      A.dim * (A.B.matrixMatrixPrimeDef P (CoreArithmeticFieldNs48.core_arithmetic_prop_of_matrix_log_lem (CoreArithmeticFieldNs48.co E.submoduleZmodDef_2 E.R e))
        ((⊤ : A.M.Sub (Fin e)).convex_measure_eq_lem_4092 (CoreArithmeticFieldNs48.lam E.z E.R))).toReal

def ConvexMeasureNs710 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (π : A.CoreArithmeticInjNs2) (E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k) (s : A.CoreArithmeticNs16), E.ArtinGaloisNs1788 π E' →
    E'.MatrixLinearNs2764 (Pair.tensor_liouville_le_lem_2 π s, 1) →
    dist (A.primeDef_126 π (E.convex_measure_eq_lem_120 ((s : A.F), 1))) (E'.convex_measure_eq_lem_120 (Pair.tensor_liouville_le_lem_2 π s, 1)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), (ConvexMeasureNs826.matrixLinearDef_900 ((E'.polynomialRingsDef_1168 (j + 1))) - ConvexMeasureNs826.matrixLinearDef_900 (E.polynomialRingsDef_1168 (j + 1)))

def WittSubspaceNs812 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F} (C : A.CoreArithmeticNs2430 k R H N z) (π : A.CoreArithmeticInjNs2)
    (E' : ConvexMeasureNs2026.Data2 (A.A₀.res π.1).M k) (s : A.CoreArithmeticNs16), C.E.ArtinGaloisNs1788 π E' → Function.Injective (fun v => (N v : ZMod π.1)) →
    E'.MatrixLinearNs2764 (Pair.tensor_liouville_le_lem_2 π s, 1) →
    primeDef_4 π.1 (fun v => zmodZmodDef_250 (N v : ZMod π.1)) (fun v => A.primeDef_126 π (z v)) (coeffDef_52 (π.2 s)) =
      E'.convex_measure_eq_lem_120 (Pair.tensor_liouville_le_lem_2 π s, 1)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs2226
