import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
import Proofs.ArtinGalois.CoreArithmeticNs1734MatrixLinearNs956

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.CoreArithmeticNs3352
open Matrix PureShimura PureShimura.CoreArithmeticNs1734 NumberField
open PureShimura.PolynomialRingsNs1684 (ArtinGaloisNs2550 CoreArithmeticNs3878 val_iff_lem_160 matrixMatrixDef_106)
open PureShimura.CoreArithmeticNs1450 (PolynomialRingsNs1332 CoreArithmeticNs3170 MatrixLinearNs2330)
def IsArtinGaloisExistsPred146 {D : PolynomialRingsNs280} (p E : ℕ) (δ : CoreArithmeticNs1920 D.n ℚ) : Prop :=
  (IsDedekindZetaDiffOnDiffExistsPred → ∃ η ∈ Algebra.adjoin ℚ {δ}, δ ∈ Algebra.adjoin ℚ {η} ∧ D.Hom D η ∧ (∃ N ≤ E, ∃ j, CoreArithmeticNs3878 (N * p ^ j) η) ∧
    ∃ N ≤ E, 0 < N ∧ IsIntegral ℤ ((N : ℚ) • η)) ∧ True
def IsCoprimeNcardAbsExistsPred2 {D : PolynomialRingsNs280} (m p E : ℕ) (t : IsPolynomialRingsEqPred490 D.n ℤ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop := 0 < m ∧
  ∀ (N : ℕ) (g : CoreArithmeticNs1920 D.n ℚ), PolynomialRingsNs1684.ConvexMeasureSitesNs p N → D.Hom D g → g *ᵥ submoduleDef_248 t = submoduleDef_248 t → CoreArithmeticNs3878 N g → (∃ A, matrixMatrixDef_106 (γ (N ^ 2)) * g = g * matrixMatrixDef_106 A) →
    Set.encard {Λ : Set (CoreArithmeticNs1920 D.n ℚ) | ∃ (s : CoreArithmeticNs1920 D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ CoreArithmeticNs3878 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : CoreArithmeticNs1920 D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s ^ m * matrixMatrixDef_106 (w (N ^ 2))⁻¹.1 * g * matrixMatrixDef_106 A}} ≤ E
def IsArtinGaloisLePred100 {D : PolynomialRingsNs280} (m p E : ℕ) (U : MatrixLinearNs1520 D.n) (t : IsPolynomialRingsEqPred490 D.n ℤ) (y x : IsPolynomialRingsEqPred490 D.n ℝ) (γ : ℕ → CoreArithmeticNs1920 D.n ℤ) (w : ℕ → matrixLinearDef_768 D.n) (𝔱 : MatrixLinearNs1520 D.n) : Prop :=
  IsCoprimeNcardAbsExistsPred2 m p E t γ w 𝔱 ∧ x ∈ D.submoduleAbsDef U y ∧ 𝔱 ≤ U ∧ (∀ M, PolynomialRingsNs1684.ConvexMeasureSitesNs p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, matrixMatrixDef_106 (w M).1 *ᵥ a ∈ U) ∧ True
def complexAnalyticDef_6 (n : ℕ) : ℕ := ((n + 1) ^ n).factorial * n.factorial
variable (S : WittSubspaceNs1120) (D : PolynomialRingsNs280) (R : ℕ)
section
variable (r₀ : ℕ) [Fact r₀.Prime]
def IsArtinGaloisExistsPred84 (c c' : ℕ) (ζ : ℂ) : Prop := 0 < c ∧
  IsAlgebraic ℚ ζ ∧ ∀ p (v : ArtinGaloisNs2550 p) y γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → MatrixLinearNs774 r₀ (γ r₀) 1 → c' < p → v.σ ζ = ζ → CoreArithmeticNs3170 (S.C D) v y →
    (S.C D).SchemesCurvesNs244 v.σ y y γ →
    ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ IsArtinGaloisExistsPred146 p (p ^ c') δ
def IsAbsEqZeroPred6 (c c' m : ℕ) : Prop := 0 < c ∧
  ∀ y k η U (t : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y → (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → GeneralPosition D U t y → D.SchemesCurvesNs30 U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : ArtinGaloisNs2550 p) γ, ArtinGaloisNs1064.LinearRecurrenceNatNs8 v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).SchemesCurvesNs244 v.σ y y γ → MatrixLinearNs774 r₀ (γ r₀) 1 → MatrixLinearNs2330 r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, PolynomialRingsNs1332 (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ val_iff_lem_160 c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        IsArtinGaloisLePred100 m p E U t y x γ w 𝔱
def CoreArithmeticNs96 : Prop := (∃ c, ∃ c' ≤ R, ∃ ζ, PolynomialRingsNs410 R ζ ∧ IsArtinGaloisExistsPred84 S D r₀ c c' ζ) ∧
  (Lie.ConvexMeasureNs18 D.L → ∃ c, ∃ c' ≤ R, IsAbsEqZeroPred6 S D r₀ c c' (complexAnalyticDef_6 D.n))
end

end PureShimuraBounds.CoreArithmeticNs3352
