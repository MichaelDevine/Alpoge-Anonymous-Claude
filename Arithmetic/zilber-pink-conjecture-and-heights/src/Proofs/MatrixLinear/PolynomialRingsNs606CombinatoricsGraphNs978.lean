import Proofs.CoreArithmetic.CoreArithmeticNs2568CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606
open Matrix
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred)
def CombinatoricsGraphNs978 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) : Prop := ∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U
def IsSubmoduleAbsExistsPred32 : Prop := ∀ n : ℕ, ∃ q : ℕ, 0 < q ∧ ∀ m ≤ n, ∀ (v : Fin m → Fin m → ℤ) (S : Set (Fin m)) i, (∀ j k, |v j k| ≤ n) →
  v i ∉ Submodule.span ℤ (v '' S) → ∃ ν, ¬ (q : ℤ) ∣ ν ⬝ᵥ v i ∧ ∀ j ∈ S, (q : ℤ) ∣ ν ⬝ᵥ v j
def IsAbsEventuallyPred4 : Prop := ∀ n (L : MatrixMatrixSumStruct n) T (R : CoreArithmeticNs2568.MatrixLinearNs932 L T) (V : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)), (matrix_linear_nonempty_lem_12 L).Nonempty → Lie.Sub L V →
  (∀ j, R.z j ∈ V → R.z (R.matrix_linear_eq_lem_8260 j) ∈ V) → ∀ i, (R.A · i) ∈ Submodule.span ℤ ((fun j => (R.A · j)) '' {j | R.z j ∈ V}) → R.z i ∈ V
def IsMatrixLinearExistsPred306 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y U (B : ℕ), D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B → CombinatoricsGraphNs978 D U →
  ∃ x 𝔱 δ, WittSubspaceNs24 D y U 0 ((B + 2) ^ c) x 𝔱 δ ∧ 𝔱 ≤ U
def IsMatrixLinearIffPred98 : Prop := ∀ D, IsPolynomialRingsNeZeroPred D → ∃ n c : ℕ, ∀ y U (B : ℕ), D.ConvexMeasureNs1540 U y → D.SchemesCurvesNs30 U B → CombinatoricsGraphNs978 D U →
  ∃ (D₁ : PolynomialRingsNs280) (ι : MatrixLinearNs898 D D₁) (X N s : ℕ) (τ : Fin s → CoreArithmeticNs1920 D₁.n ℚ), IsPolynomialRingsNeZeroPred D₁ ∧ D₁.n ≤ n ∧ IsMatrixPrimeNormExistsPred4 D D₁ ι X X ∧ X + N ≤ (B + 2) ^ c ∧ 0 < N ∧
    (∀ j, D₁.Hom D₁ (τ j) ∧ CoreArithmeticNs3878 N (τ j)) ∧ (∀ a, a ∈ U ↔ ∀ j, τ j *ᵥ ι *ᵥ a = ι *ᵥ a) ∧
    ∀ M, 0 < M → 3 ∣ M → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ β ∈ D₁.core_arithmetic_eq_of_matrix_lem_476 M, ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι
def IsMatrixLinearEqPred1076 : Prop := IsSubmoduleAbsExistsPred32 → IsAbsEventuallyPred4 → IsMatrixLinearExistsPred306 → CoreArithmeticNs2568.IsPolyLogSuppNeZeroPred → CoreArithmeticNs2568.IsTotDegExistsPred4 → CoreArithmeticNs2568.IsDiscrFinrankExistsPred2 → CoreArithmeticNs2568.IsMatrixExistsPred210 → CoreArithmeticNs2568.IsCoprimeNormIffPred → IsMatrixLinearIffPred98
def IsMatrixLinearExistsPred202 : Prop := ∀ D D₁ (ι : MatrixLinearNs898 D D₁) N X, IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D₁ → IsMatrixPrimeNormExistsPred4 D D₁ ι N X → ∃ (e : ℕ) (j : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < e ∧ e ≤ D₁.n ∧
  (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ Γ₁ ≤ D₁.core_arithmetic_eq_of_matrix_lem_476 3, (∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * matrixMatrixDef_106 γ.1 = matrixMatrixDef_106 β.1 * ι) → ∀ k, ∀ f ∈ norm_ne_zero_of_deriv_inj_lem D₁ Γ₁ k,
    (fun y => j y ^ k * f (coreArithmeticDef_224 ι y)) ∈ norm_ne_zero_of_deriv_inj_lem D Γ (e * k)
def IsMatrixLinearEqPred1768 (S : WittSubspaceNs1120) : Prop := CoreArithmeticNs3740.IsLogCardExistsPred10 S → IsMatrixLinearIffPred98 → IsMatrixLinearExistsPred202 → NcardStruct4 → artinGaloisDef_446
end PureShimura.PolynomialRingsNs606
