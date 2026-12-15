import Proofs.PolynomialRings.PolynomialRingsNs606NormNeZero
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix Complex MvPolynomial
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CoreArithmeticNs40 CombinatoricsGraphNs186 CoreArithmeticNs86)
open CoreArithmeticNs3740 (ArtinGaloisNs72 polynomial_rings_eq_of_matrix_lem_166)
open E (AlgClosureLoc10 IsMatrixLinearExistsPred124 MatrixLinearNs946 WittSubspaceStruct140)
open MatrixLinearNs806 (MatrixLinearNs1724)
variable (S : WittSubspaceNs1120)
def IsPolynomialRingsExistsPred404 : Prop := ∀ D, ArtinGaloisNs72 D → PureShimuraBounds.Y.WittSubspaceNs304 (PureShimuraBounds.Y.CoreArithmeticNs3798 D) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ y U (B M : ℕ), D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 M) U y ((B + M + 2) ^ c)
def IsMvpolyPolyCoeffLePred12 : Prop := ∀ D, ArtinGaloisNs72 D → PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3352.PolynomialRingsNs2010 S D).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 D)) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.finrankDef_12 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η →
  D.ArtinGaloisNs1668 V y → D.SchemesCurvesNs30 V B' → D.Hom D δ → CoreArithmeticNs3878 N δ → abelianHeightsDef_396 D (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, CombinatoricsGraphNs186 X (P.coeff μ)) ∧ ∀ x ∈ D.submoduleAbsDef V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (coreArithmeticDef_224 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₀ x)
      (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₁ (coreArithmeticDef_224 δ x))) (q i)) P = 0
end PureShimura.PolynomialRingsNs606
