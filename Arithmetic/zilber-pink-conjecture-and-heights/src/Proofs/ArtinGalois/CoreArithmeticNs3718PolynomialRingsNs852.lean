import Proofs.CoreArithmetic.PureShimuraBoundsCoreArithmeticExists
import Proofs.ArtinGalois.PolynomialRingsNs2102CoreArithmeticInj

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3718
open PureShimura PureShimura.PolynomialRingsNs280 MvPolynomial PolynomialRingsNs2102
open TensorLiouvilleNs194 (ArtinGaloisNs2926 MatrixLinearNs98 MatrixLinearNs92 sum_eq_lem_420 IsAnalyticExistsPred ComplexAnalyticNs30)
open AbelianHeightsNs16 (CoreArithmeticNs1810)

def PolynomialRingsNs852 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (w : ℕ) {m : ℕ} (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ) : Prop := PolynomialRingsNs1402.MatrixLinearNs1928 D η ∧
  (∀ i, (η · i) ∈ D.IsNormAbsExistsPred8 ∧ CoreArithmeticNs1810 D Γ w (η · i)) ∧ ∀ φ ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Γ w φ → ∃ c : Fin m → ℂ, ∀ y ∈ D.X, φ y = c ⬝ᵥ η y
def CoreArithmeticNs6 {n r' : ℕ} (L : MatrixMatrixSumStruct n) (J : Fin n → ℝ) (Θ : Fin r' → MatrixLinearNs718 L J → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) (M R : ℕ) : Prop :=
  ∃ (r : ℕ) (θ : Fin r → MatrixLinearNs718 L J → ℂ) (ξ : ℂ) (𝒬 : Set (Fin r → MvPolynomial (Fin r') ℂ)), MvpolyPolyStruct254 L J Θ Λ R ξ ∧ ArtinGaloisNs80 L J θ M R ξ ∧
    (∀ P ∈ 𝒬, ∀ i, PolynomialRingsNs8 R (P i) ∧ ∀ d, (P i).coeff d ∈ IntermediateField.adjoin ℚ {ξ}) ∧
      ∀ y ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 L J, ∀ x ∈ cone_2 L J Θ {y}, (∀ P ∈ 𝒬, MatrixLinearNs98 P x = 0 ∨ MatrixLinearNs98 P x ∈ cone_2 L J θ {y}) ∧ ∃ P ∈ 𝒬, MatrixLinearNs98 P x ≠ 0

def IsArtinGaloisExistsPred316 : Prop := ∀ (D : PolynomialRingsNs280) M w d, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, 3 ∣ M → Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M) ≠ 0 →
  (∀ n (f : _ → Fin n → ℂ), (∀ i, CoreArithmeticNs3740.CoreArithmeticStepNs2 D Γ 1 w (f · i)) → PolynomialRingsNs1402.MatrixLinearNs1928 D f → n ≤ d) →
  (∀ y ∈ D.X, ∃ f ∈ D.IsNormAbsExistsPred8, CoreArithmeticNs1810 D Γ w f ∧ f y ≠ 0 ∧ ∀ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, β ∉ Γ → f (arithmeticAction β y) = 0) →
    ∃ m ≤ d, ∃ (u : _ → Fin (Γ.relIndex (D.core_arithmetic_eq_of_matrix_lem_476 M)) → Fin m → ℂ), ∃ o, ConvexMeasureNs1758 D M w u Γ o ∧ PolynomialRingsNs852 D Γ w (u · o)
def IsSubmoduleIffPred8 : Prop := IsPolynomialRingsEqPred1150 fun D M k r θ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o b, ContainsSpecialLinear b → D.n + r + j + N + m ≤ b → IsAbsExistsPred132 D M b →
  IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ) → ConvexMeasureNs1758 D M (k * j) u Γ o → PolynomialRingsNs852 D Γ (k * j) (u · o) → ∃ (Φ : _) (u' : _ → Fin N → Fin m → ℂ), ∃ o',
    PolynomialRingsNs8 (A 20 b) Φ ∧ ConvexMeasureNs1758 D M (k * j) u' Γ o' ∧ ArtinGaloisNs2824 Φ D u' θ j ∧ PolynomialRingsNs852 D Γ (k * j) (u' · o')
def IsAnalyticLtPred2 : Prop := IsPolynomialRingsEqPred1150 fun D M k _ _ _ => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o, 0 < j → ConvexMeasureNs1758 D M (k * j) u Γ o → PolynomialRingsNs852 D Γ (k * j) (u · o) →
  ∀ c : ComplexAnalyticNs6.ComplexAnalyticNs30 D, AnalyticOnNhd ℂ (fun v => u (c.pt v) o) c.Ω ∧ sum_eq_lem_420 c.Ω (fun v => u (c.pt v) o) ∧ IsAnalyticExistsPred c.Ω fun v => u (c.pt v) o
def IsCardNormExistsPred : Prop := IsPolynomialRingsEqPred1150 fun D M k _ θ 𝒯 => (∀ T ∈ 𝒯, T.card = 1) → ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ j m (η : _ → Fin m → ℂ) r' θ' s R ζ, 0 < j → s.factorial ∣ j →
  ContainsSpecialLinear R → s + k * j ≤ R → PolynomialRingsNs852 D Γ (k * j) η → (∃ C : ℝ, ∀ y ∈ D.X, ‖η y‖ ≤ C * ‖θ y‖ ^ j) → MvpolyPolyStruct254 D.L D.y₀ (r := r') θ' Γ s ζ →
    ∃ Θ l a, l ≤ R ∧ ComplexAnalyticNs30 D η θ' Θ 1 l a ∧ MatrixLinearNs92 D.X η (fun y => MatrixLinearNs98 a (η y)) ∧ IsArtinGaloisEqPred1512 (A 9 R) (· ∈ ArtinGaloisNs2926 D.X fun y => MatrixLinearNs98 a (η y)) ∧
      MatrixLinearNs92 D.X (fun y => artinGaloisDef_98 𝒯 1 (θ y) Fin.elim0) Θ
def IsArtinGaloisLePred78 : Prop := IsPolynomialRingsEqPred1150 fun D M k r θ 𝒯 => ∀ j N m (u : _ → Fin N → Fin m → ℂ) Γ o Φ b, ContainsSpecialLinear b → r + j + m ≤ b → IsArtinGaloisEqPred1512 b (· ∈ ArtinGaloisNs2926 D.X θ) →
  PolynomialRingsNs8 b Φ → ConvexMeasureNs1758 D M (k * j) u Γ o → ArtinGaloisNs2824 Φ D u θ j → IsArtinGaloisEqPred1512 (A 9 b) (IsPolynomialRingsExistsPred280 D.X (u · o) fun y => artinGaloisDef_98 𝒯 1 (θ y) Fin.elim0)
def IsCardLePred100 : Prop := ∀ (D : PolynomialRingsNs280) (κ ι : Type) [Fintype κ] [Fintype ι] r η θ' Θ k l a (Z : _ → ι → ℂ) b, ComplexAnalyticNs30 D (κ := κ) (r := r) η θ' Θ k l a →
  ContainsSpecialLinear b → Fintype.card κ + Fintype.card ι + r + l ≤ b → (∀ m, PolynomialRingsNs8 b (a m)) → IsArtinGaloisEqPred1512 b (IsPolynomialRingsExistsPred280 D.X η Z) → IsArtinGaloisEqPred1512 (A 9 b) (IsPolynomialRingsExistsPred280 D.X Θ Z)
def IsArtinGaloisExistsPred38 : Prop := ∀ (B ι κ : Type) [Fintype ι] [Fintype κ] (X : Set B) (Z : B → ι → ℂ) (Θ : B → κ → ℂ) b, ContainsSpecialLinear b →
  Fintype.card ι + Fintype.card κ ≤ b → IsArtinGaloisEqPred1512 b (IsPolynomialRingsExistsPred280 X Θ Z) → MatrixLinearNs92 X Z Θ → ∀ x ∈ ArtinGaloisNs2926 X Θ, ∃ P : ι → MvPolynomial κ ℂ, (∀ i, PolynomialRingsNs8 (A 20 b) (P i)) ∧
    MatrixLinearNs98 P x ≠ 0 ∧ ∀ y ∈ X, ∀ s : ℂ, s ≠ 0 → ∃ t : ℂ, MatrixLinearNs98 P (s • Θ y) = t • Z y
def CoreArithmeticNs1006 : Prop := ∀ b, ContainsSpecialLinear b → ∃ ξ, (∀ z : ℂ, PolynomialRingsNs410 b z → z ∈ IntermediateField.adjoin ℚ {ξ}) ∧
  ∀ n (L : MatrixMatrixSumStruct n) J r (θ : Fin r → MatrixLinearNs718 L J → ℂ) Γ ζ, MvpolyPolyStruct254 L J θ Γ b ζ → MvpolyPolyStruct254 L J θ Γ (A 9 b) ξ
def MeasurableExpNormStruct : Prop := CoreArithmeticNs186 fun L J M s => ∀ Γ, WittSubspaceNs16 L J Γ s → ∀ r (Θ : Fin r → MatrixLinearNs718 L J → ℂ) ζ, MvpolyPolyStruct254 L J Θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J M) s ζ →
  ∃ R < ackermannBound s, s ≤ R ∧ ContainsSpecialLinear R ∧ CoreArithmeticNs6 L J Θ (Γ ⊓ core_arithmetic_eq_of_matrix_lem_476 L J M) M R
def IsComplexAnalyticEqPred66 : Prop := IsArtinGaloisExistsPred236 → mvpolyPolyDef_1148 → LinIndepAbsStruct → IsArtinGaloisExistsPred424 → IsArtinGaloisExistsPred316 → IsSubmoduleIffPred8 → IsAnalyticLtPred2 → IsCardNormExistsPred → IsArtinGaloisLePred78 → IsCardLePred100 → IsArtinGaloisExistsPred38 → CoreArithmeticNs1006 → ∀ F, ArtinGaloisStruct214 F → PolynomialRingsNs1402.CardNcardAbsStruct2 F → MeasurableExpNormStruct
def IsMvpolyPolyMatrixEventuallyPred : Prop := PolynomialRingsNs1500 → MeasurableExpNormStruct → WittSubspaceNs138 → IsCoreArithmeticExistsPred456

end PureShimuraBounds.CoreArithmeticNs3718
