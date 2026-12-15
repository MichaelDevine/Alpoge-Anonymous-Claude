import Proofs.CoreArithmetic.CoreArithmeticNs300CoreArithmeticExists
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
open MatrixLinearNs1676
def CoreArithmeticNs694 : Prop := ∀ D₀ m₀ ρ₀ h_eq_hyp_6376 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, ArtinGaloisNs2300 (D := D₀) (m := m₀) ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀ →
  MatrixStruct80 D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight H₀ y' s₀ → MatrixStruct80 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ ConvexMeasureCellNs6 ρ₀ a₀ φ₀, b * polynomial_rings_eq_of_matrix_lem_166 e₁ = polynomial_rings_eq_of_matrix_lem_166 e₁ * b) →
  CoreArithmeticNs466 ρ₀ h_eq_hyp_6376 a₀ (coreArithmeticDef_224 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs2588 ρ₀ h_eq_hyp_6376 a₀ y₀ z₀ t₀ e₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs332 H₀ y' s₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₁).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₁).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.matrixDef_674 ρ₀ h_eq_hyp_6376 a₀ (φ₀*φ₁) e₁).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 72) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → CoreArithmeticNs3162 (m := m) ρ ψ a z (coreArithmeticDef_224 ι y₀) t e X q → PolynomialRingsNs1332 ρ ψ a z ι ρ₀ h_eq_hyp_6376 a₀ z₀ e₀ e X → MatrixLinearNs974 D X α →
    l * α = α * t i → SchemesCurvesNs116 ρ ψ a (artin_galois_iff_lem_86 α) (e i) e' → IsMatrixMatrixExistsPred24 X e' → MatrixStruct80 D l H φ (coreArithmeticDef_224 (α * ι) c₀) → IsMatrixMatrixExistsPred24 1 φ → φ * ι' = α * ι * φ₀ →
    IsMatrixPrimeNormExistsPred4 H₀ H ι' X X → WittSubspaceNs304 H ι' s₀ s → SchemesCurvesNs922 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : CoreArithmeticNs1920 m ℤ) A, 0 < N →
      A = (fun x => coreArithmeticDef_224 φ x + coreArithmeticDef_224 (α * ι) c₀) '' SchemesCurvesNs450 H (artin_galois_iff_lem_86 l') → ∀ x ∈ A, ∀ x' ∈ A, MatrixLinearNs774 (d * N) g 1 → (PolynomialRingsNs1684.matrixMatrixDef_106 g)ᵀ * ψ * PolynomialRingsNs1684.matrixMatrixDef_106 g = ψ →
      PolynomialRingsNs1684.matrixMatrixDef_106 g * (1 - e') = 1 - e' → artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) * (matrixDef_326 ρ z x * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z x' * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) →
      ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, matrixMatrixDef_106 γ * l = l * matrixMatrixDef_106 γ ∧ arithmeticAction γ '' A = A ∧ arithmeticAction γ x = x' ∧
        ∀ y, coreArithmeticDef_224 l y = y → artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g) * (matrixDef_326 ρ z y * artin_galois_iff_lem_86 e') = matrixDef_326 ρ z (arithmeticAction γ y) * artin_galois_iff_lem_86 e' * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 g)
theorem CoreArithmeticNs694.core_arithmetic_eq_lem_15082 : CoreArithmeticNs694  → IsCoreArithmeticExistsPred344  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304.sum_mem_lem_736 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance CoreArithmeticNs694.coe : Coe (CoreArithmeticNs694 ) (IsCoreArithmeticExistsPred344 ) := ⟨CoreArithmeticNs694.core_arithmetic_eq_lem_15082⟩
end PureShimura.CoreArithmeticNs300
