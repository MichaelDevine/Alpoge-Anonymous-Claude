import Proofs.ArtinGalois.PolynomialRingsNs1402PolynomialRingsNs402
import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open W (deriv_eq_zero_lem coreArithmeticDef_224 IsMatrixMatrixExistsPred24 CoreArithmeticNs40 CoreArithmeticNs146)
open CoreArithmeticNs3740 (CoreArithmeticStepNs2 ConvexMeasureCellNs8)

def CoreArithmeticNs1934 {Y κ : Type} (X : Set Y) (s : Y → κ → ℂ) (p : κ → ℂ) : Prop :=
  ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ X, eval (s y) P = 0) → eval p P = 0
def abelianHeightsDef_396 (D : PolynomialRingsNs280) {κ : Type} [Fintype κ] (M w : ℕ) (s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := (∀ i, D.ArtinGaloisNs1316 M w (s · i)) ∧
  ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖s y‖ ^ k
def sumDef_8 {κ κ' : Type} (a : κ → ℂ) (b c : κ' → ℂ) (i : κ × κ' × κ') : ℂ := a i.1 * (b i.2.1 * c i.2.2)
def IsCompactMatrixNormExistsPred2 : Prop := ∀ (D : PolynomialRingsNs280) M w (κ : Type) [Fintype κ] (s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), 0 < M → 3 ∣ M → 0 < w → abelianHeightsDef_396 D M w s →
  (∀ y ∈ D.X, s y ≠ 0) ∧ (∃ L : Matrix (Fin (deriv_eq_zero_lem D + 1)) κ ℂ, CoreArithmeticNs146 D.X fun y => L *ᵥ s y) ∧ ∀ (a p : κ → ℂ) (ε : ℝ), ∀ K ⊆ D.X, IsCompact K →
    (∀ x ∈ D.X \ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) K, ‖a ⬝ᵥ s x‖ ≤ ε * ‖s x‖) → CoreArithmeticNs1934 D.X s p → ε * ‖p‖ < ‖a ⬝ᵥ p‖ → ∃ x ∈ K, ConvexMeasureNs1122 (s x) p
def IsPolynomialRingsEqPred524 : Prop := IsConvexMeasureEqPred2 → PolynomialRingsNs1568.MvpolyPolyIdealStruct6 → PolynomialRingsNs1568.IsMvpolyPolyValIffPred2 → MatrixLinearNs1676.IsMatrixNormExistsPred → IsCompactMatrixNormExistsPred2
def IsNormExistsPred70 : Prop := ∀ (D : PolynomialRingsNs280) k (κ : Type) [Fintype κ] (u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ), AbelianHeightsNs490 D k u → (∀ y ∈ D.X, u y ≠ 0) ∧
  ∀ Γ Y j f, ConvexMeasureCellNs8 D Γ Y → CoreArithmeticStepNs2 D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
def IsPolynomialRingsEqPred508 : Prop := IsConvexMeasureEqPred2 → MatrixLinearNs1676.IsMatrixNormExistsPred → IsNormExistsPred70
def IsFinrankPrimeValExistsPred : Prop := ∀ (Y κ : Type) [Fintype κ] (S : Set Y) (s : Y → κ → ℂ) d R, ContainsSpecialLinear R → Fintype.card κ ≤ R → d ≤ R → (∀ y ∈ S, PolynomialRingsNs402 R (s y)) →
  IsArtinGaloisEqPred1512 (A 1 R) fun p : κ → ℂ => ∀ j ≤ d, ∀ P : MvPolynomial κ ℂ, P.IsHomogeneous j → (∀ y ∈ S, eval (s y) P = 0) → eval p P = 0
def IsMatrixCardExistsPred4 : Prop := ∀ (D : PolynomialRingsNs280) Γ k (κ : Type) [Fintype κ] (s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) Δ d R, ∀ S ⊆ D.X, ContainsSpecialLinear R → Fintype.card κ ≤ R → d ≤ R →
  Δ * (k + 1) ^ deriv_eq_zero_lem D * (deriv_eq_zero_lem D + 1) ^ deriv_eq_zero_lem D ≤ d → (∀ i, CoreArithmeticStepNs2 D Γ 1 k (s · i)) →
  (∀ k n (f : _ → Fin n → ℂ), (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f · i)) → MatrixLinearNs1928 D f → n ≤ Δ * (k + 1) ^ deriv_eq_zero_lem D) →
  (∃ L : Matrix (Fin (deriv_eq_zero_lem D + 1)) κ ℂ, CoreArithmeticNs146 D.X fun y => L *ᵥ s y) → (∀ y ∈ S, PolynomialRingsNs402 R (s y)) →
  (∀ j ≤ d, ∀ f, CoreArithmeticStepNs2 D Γ 1 (k * j) f → (∀ y ∈ S, f y = 0) → ∀ y ∈ D.X, f y = 0) → IsArtinGaloisEqPred1512 (A 1 R) (CoreArithmeticNs1934 D.X s)
def IsPolynomialRingsEqPred1456 : Prop := PolynomialRingsNs1568.IsMvpolyPolyValIffPred2 → IsMvpolyPolyLinIndepExistsPred → IsMatrixCardExistsPred4
def IsPolynomialRingsExistsPred72 : Prop := ∀ (D : PolynomialRingsNs280) α N, D.MatrixLinearNs62 D α → IsMatrixMatrixExistsPred24 N α → IsMatrixMatrixExistsPred24 N α⁻¹ → ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ M k f, D.ArtinGaloisNs1316 M k f → (D.ArtinGaloisNs1316 (M * q) k fun y => j y ^ k * f (coreArithmeticDef_224 α y)) ∧ ∃ g, D.ArtinGaloisNs1316 (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (coreArithmeticDef_224 α y)
def IsPolynomialRingsEqPred636 : Prop := CoreArithmeticNs3740.ArtinGaloisStruct496 → CoreArithmeticNs3740.ArtinGaloisNs3102 → IsPolynomialRingsExistsPred72
def IsDiscrPrimeExistsPred2 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, p.2 = arithmeticAction γ p.1 → γ = 1
def IsPolynomialRingsEqPred594 : Prop := Lie.IsFinrankClosedConvexExistsPred → IsDiscrPrimeExistsPred2
def IsPolynomialRingsEventuallyPred10 : Prop := ∀ (D : PolynomialRingsNs280) M w r (z z' : _ → Fin r → ℂ) Δ M₁ w₁ r₁ (z₁ : _ → Fin r₁ → ℂ) Δ₁ α, ∀ y ∈ D.X, CoreArithmeticNs40 D M w z Δ →
  CoreArithmeticNs40 D M₁ w₁ z₁ Δ₁ → ArtinGaloisNs2082 D y α → M ∣ M₁ → abelianHeightsDef_396 D M₁ w z' → (∀ x ∈ D.X, ConvexMeasureNs1122 (z (coreArithmeticDef_224 α x)) (z' x)) →
  abelianHeightsDef_396 D M₁ (w₁ + (w + w)) (fun x => sumDef_8 (z₁ x) (z x) (z' x)) ∧ ∀ p₁ p, ConvexMeasureNs1122 (z₁ y) p₁ → ConvexMeasureNs1122 (z y) p → ∀ᶠ q in 𝓝 (p₁, p),
    CoreArithmeticNs1934 D.X (fun x => sumDef_8 (z₁ x) (z x) (z' x)) (sumDef_8 q.1 q.2 q.2) → ConvexMeasureNs1122 (z₁ y) q.1 ∧ ConvexMeasureNs1122 (z y) q.2
def IsPolynomialRingsEqPred640 : Prop := PolynomialRingsNs1568.IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsPolynomialRingsIffPred → IsCompactMatrixNormExistsPred2 → IsDiscrPrimeExistsPred2 → IsPolynomialRingsEventuallyPred10
def IsPolynomialRingsEqPred1424 : Prop := MatrixLinearNs2372.F.IsArtinGaloisExistsPred448 → CoreArithmeticNs3740.IsPolynomialRingsIffPred → CoreArithmeticNs1860 (A 20)
def IsPolynomialRingsEqPred234 : Prop := PolynomialRingsNs1568.IsMvpolyPolyValIffPred2 → CoreArithmeticNs3740.IsPolynomialRingsIffPred → CardStruct2 → IsArtinGaloisExistsPred538 → IsCompactMatrixNormExistsPred2 → IsMatrixCardExistsPred4 → IsPolynomialRingsExistsPred72 → IsPolynomialRingsEventuallyPred10 → CoreArithmeticNs1860 (A 20) → ∀ F, PolynomialRingsNs712 F → IsMatrixDetCardExistsPred F

end PureShimuraBounds.PolynomialRingsNs1402
