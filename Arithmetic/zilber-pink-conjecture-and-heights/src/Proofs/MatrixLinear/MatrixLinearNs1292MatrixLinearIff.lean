import Proofs.MatrixLinear.MatrixLinearNs1292LinearRecurrenceNs94
import Proofs.ArtinGalois.MatrixLinearNs832CoreArithmeticNs2402
import Proofs.ArtinGalois.TensorLiouvilleNs180CoreArithmeticNs82

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred)
theorem matrix_linear_iff_lem_164 {σ K : Type} [Fintype σ] [Field K] {R : ℕ} {x : σ → K} : IsArtinGaloisEqPred1018 K R x ↔ LinearRecurrenceNs128 R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
variable (F : Sc)
def IsMvpolyPolySumExistsPred10 : Prop := ∀ R (σ : Type) [Fintype σ] (S : Set (σ → ℂ)), ContainsSpecialLinear R → Fintype.card σ ≤ R → (∀ x ∈ S, LinearRecurrenceNs128 R x) →
  ∃ m ≤ F R, ∃ b : Module.Basis (Fin m) ℤ (Submodule.span ℤ S), ∀ i, LinearRecurrenceNs128 (F R) (b i).1
def IsLinIndepExistsPred20 : Prop := ∀ R n (U : MatrixLinearNs1520 n), ContainsSpecialLinear R → n ≤ R → (WittSubspaceNs628 R U → MatrixLinearNs806.MatrixLinearNs1724 U (F R)) ∧ (MatrixLinearNs806.MatrixLinearNs1724 U R → WittSubspaceNs628 R U)
def IsMatrixSumExistsPred8 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ m ≤ D.n, ∃ (E : Fin m → PolynomialRingsNs280) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, ArtinGaloisNs818 (E j) (F R) ∧ IsPolynomialRingsNeZeroPred (E j) ∧ MatrixLinearNs1734 (F R) (π j) ∧ MatrixLinearNs1734 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ (∀ y ∈ D.X, ∑ j, coreArithmeticDef_224 (ι j * π j) y = y) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0
def IsPolySeparableInjExistsPred : Prop := ∀ D 𝔱 R, ArtinGaloisNs818 D R → WittSubspaceNs628 R 𝔱 → SchemesCurvesNs.One D 𝔱 → ∃ ρ : SchemesCurvesNs.ArtinGaloisNs2632 D 𝔱, (∀ i, LinearRecurrenceNs128 (F R) (ρ.e i)) ∧ CoreArithmeticNs3798 (F R) ρ.ω
def IsMatrixLinearExistsPred206 : Prop := ∀ D c 𝔱 U R, ArtinGaloisNs1806 R D c 𝔱 → CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U → ∃ D₁ h_step_hyp_8978 φ z, MatrixLinearNs832.MatrixLinearNs1300 c 𝔱 U D₁ h_step_hyp_8978 φ z ∧ ArtinGaloisNs818 D₁ (F R) ∧ WittSubspaceNs628 (F R) h_step_hyp_8978 ∧
  CoreArithmeticNs3798 (F R) φ ∧ LinearRecurrenceNs128 (F R) z
def IsPolyCoeffNatDegNeZeroPred8 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 x R, PolynomialRingsNs1906 R D.L → WittSubspaceNs628 R 𝔱 → CoreArithmeticNs1734.LinearRecurrenceNs158 D 𝔱 x → ∃ δ₀, TensorLiouvilleNs180.CoreArithmeticNs82 D 𝔱 δ₀ ∧ MatrixLinearNs1734 (F R) δ₀ ∧
  (∀ δ, CoreArithmeticNs1734.LinearRecurrenceNs20 D 𝔱 δ → ∃ P : Polynomial ℚ, δ = Polynomial.aeval δ₀ P) ∧ ∃ P : Polynomial ℂ, D.artinGaloisDef_152 x = Polynomial.aeval (CoreArithmeticNs3762.coeff_deg_sum_mem_lem δ₀) P
end PureShimuraBounds.MatrixLinearNs1292
