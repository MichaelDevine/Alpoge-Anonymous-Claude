import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352
import Proofs.ArtinGalois.ComplexAnalyticNs108ArtinGaloisNs950

set_option autoImplicit false
noncomputable section
namespace PureShimura.ConvexMeasureNs1604
open Matrix PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.CoreArithmeticNs3762
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisNs1728)

def MvpolyPolyIdealStruct8 : Prop := ∀ (κ : Type) [Fintype κ] (P : Ideal (MvPolynomial κ ℂ)) a b (R : Set κ), P.IsPrime → b ∉ P →
  (∀ B : ℝ, ∃ C : ℝ, ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 → (∀ j ∈ R, ‖y j‖ ≤ B) →
    ‖MvPolynomial.eval y a / MvPolynomial.eval y b‖ ≤ C) →
  ∃ Q : Polynomial (MvPolynomial R ℂ), Q.Monic ∧ ∀ y ∈ MvPolynomial.zeroLocus ℂ P, MvPolynomial.eval y b ≠ 0 →
    Q.eval₂ (MvPolynomial.eval fun j : R => y j) (MvPolynomial.eval y a / MvPolynomial.eval y b) = 0
def PolySeparableInjStruct : Prop := ∀ (D : PolynomialRingsNs280) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, H.MatrixLinearNs2350 D q (𝒜 i) ∧ H.MatrixLinearNs2350 D q (𝒜 i)⁻¹) ∧
    ∀ i, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, 𝒜 i * submoduleDef_162 γ = submoduleDef_162 δ * 𝒜 i) ∧ ∀ α, H.MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i
def ConvexMeasureStruct12 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A, (A ∈ T.Op → A ≤ m.Γ → m.SchemesCurvesNs856 V A → ∀ g ∈ m.Γ, ∀ x, m.MatrixLinearNs774 V A (g • x) x → g ∈ A) ∧
  (m.ConvexMeasureSitesNs A → ∀ x x', m.MatrixLinearNs774 V m.Γ x x' → ∃ g ∈ m.Γ, m.MatrixLinearNs774 V A (g • x) x')
def IsIdealExistsPred12 : Prop := IsPolynomialRingsEqPred1216 fun _ m V p => ∀ A, m.ConvexMeasureSitesNs A → ¬ p ∣ A.relIndex m.Γ → m.SchemesCurvesNs856 V A
def PolynomialRingsStruct424 : Prop := IsPolynomialRingsEqPred1216 fun T m V _ => ∀ A σ Φ c, m.ConvexMeasureSitesNs A → m.SchemesCurvesNs856 V A → T.CoreArithmeticNs3736 σ Φ → ArtinGaloisNs1728 V σ → (∀ i, Φ (m.z i) = m.z i) →
  (∀ f ∈ T.polynomial_rings_exists_lem A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) → m.ArtinGaloisNs1088 V c → m.WittSubspaceNs42 AlgebraicNumbers c → T.CombinatoricsGraphNs820 σ Φ A c c → ∀ f ∈ m.B V A, Φ f ∈ m.B V A ∧
    (∀ w, m.PolynomialRingsNs106 V w → w.valuation (T.ι (Φ f - f)) < 1) ∧ ∀ x, m.ArtinGaloisNs1088 V x → V.valuation (T.ev x (Φ f - f)) < 1
def IsSuppValExistsPred : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p (g : T.G), ArtinGaloisNs636 m V p → (∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → m.ArtinGaloisNs1088 V x → ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x)) →
  (∀ x, m.ArtinGaloisNs1088 V x → ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x)) ∧ ∀ w, m.PolynomialRingsNs106 V w → ∃ c ∈ m'.χ, ∀ i ∈ c.support, ∀ j,
    w.valuation (T.ι (T.ρ g⁻¹ (m'.z j))) ≤ w.valuation (T.ι (T.ρ g⁻¹ (m'.z i)))
def IsPolynomialRingsIffPred40 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644) V p (g : T.G) A A', T.IsCompactAbsExistsPred2 → ArtinGaloisNs636 m V p → ArtinGaloisNs636 m' V p → A ≤ m.Γ → A' ≤ m'.Γ → m.SchemesCurvesNs856 V A →
  m'.SchemesCurvesNs856 V A' → (∀ a ∈ A, g * a * g⁻¹ ∈ m'.Γ) → (∀ a ∈ A', g⁻¹ * a * g ∈ m.Γ) →
  (∀ x, (∃ s : ℂˣ, m.ArtinGaloisNs1088 V (s • x)) ↔ ∃ s : ℂˣ, m'.ArtinGaloisNs1088 V (s • g • x)) → m.MatrixLinearNs62 V m' g
def IsMatrixLinearEventuallyPred32 : Prop := ∀ (T : CombinatoricsGraphNs618) (m m' : T.MatrixLinearNs1644), (∀ g, IsPrimeValExistsPred4 fun _ V => m.MatrixLinearNs62 V m' g) ∧ ∀ x, m.WittSubspaceNs42 AlgebraicNumbers x → IsPrimeValExistsPred4 fun _ V => m.ArtinGaloisNs1088 V x
def MvpolyPolyTotDegStruct32 : Prop := ∀ (T : CombinatoricsGraphNs618) (_ : T.MatrixLinearNs1644) (ι : Type) [Fintype ι] [Nonempty ι] (j : ℕ) (f : T.R) (u : ι → T.R) (C : ℝ), 0 < j → T.PolynomialRingsNs64 j f →
  (∀ i, T.PolynomialRingsNs64 j (u i)) → (∀ x, ‖T.ev x f‖ ≤ C * ‖fun i => T.ev x (u i)‖) →
    IsPrimeValExistsPred4 fun _ V => ∀ x, ∃ i, V.valuation (T.ev x f) ≤ V.valuation (T.ev x (u i))

section
variable {T : CombinatoricsGraphNs618} {D D' : PolynomialRingsNs280} (o : ArtinGaloisNs300 T D) (α : Matrix (Fin D'.n) (Fin D.n) ℚ)
def ConvexMeasureCellNs8 (N : ℕ) (A : Subgroup T.G) : Prop := ∀ g, g ∈ A ↔ ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 N, α * o.mat g = matrixMatrixDef_106 γ.1 * α
def IsConvexMeasureExistsPred2 (x : T.X) : IsPolynomialRingsEqPred490 D'.n ℝ := mvpoly_poly_eq_lem_4 α (o.pr x)
end
def IsComplexAnalyticEqPred104 (P : ∀ (T : CombinatoricsGraphNs618) (D D' : PolynomialRingsNs280) (_ : ArtinGaloisNs300 T D) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : D'.LinearRecurrenceNs6), T.MatrixLinearNs1644 → Prop) : Prop :=
  ∀ T D D' o α C m, (∃ d, ArtinGaloisNs3002 D D' d α) → Is o α C 3 m → P T D D' o α C m
def WittSubspaceNs1056 {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := y ∈ D.X ∧ ∀ i j, IsAlgebraic ℚ (C.θ 3 y i / C.θ 3 y j)
def IsPolynomialRingsIffPred54 : Prop := IsComplexAnalyticEqPred104 fun T _ D' o α C m => (∀ y ∈ D'.X, ∃ x, IsConvexMeasureExistsPred2 o α x = y ∧ (WittSubspaceNs1056 C y → m.WittSubspaceNs42 AlgebraicNumbers x)) ∧ (∀ x, IsConvexMeasureExistsPred2 o α x ∈ D'.X ∧
    (m.WittSubspaceNs42 AlgebraicNumbers x → WittSubspaceNs1056 C (IsConvexMeasureExistsPred2 o α x)) ∧ (∀ x', IsConvexMeasureExistsPred2 o α x = IsConvexMeasureExistsPred2 o α x' ↔ ∃ s : ℂˣ, x' = s • x) ∧
    ∀ p (v : CoreArithmeticNs226 p), (∃ s : ℂˣ, m.ArtinGaloisNs1088 v.V (s • x)) ↔ IsArtinGaloisExistsPred334 v C (IsConvexMeasureExistsPred2 o α x)) ∧
  (∀ d δ, ArtinGaloisNs3002 D' D' d δ → ∃ g, α * o.mat g = δ * α) ∧ (∀ g δ x, α * o.mat g = δ * α → IsConvexMeasureExistsPred2 o α (g • x) = mvpoly_poly_eq_lem_4 δ (IsConvexMeasureExistsPred2 o α x)) ∧
  ∀ N, 0 < N → 3 ∣ N → ∃ A, ConvexMeasureCellNs8 o α N A ∧ m.ConvexMeasureSitesNs A ∧ ∀ p, p.Prime → N ∈ IsSumEqZeroPred4 D'.n p → ¬ p ∣ A.relIndex m.Γ
def IsPolynomialRingsIffPred14 : Prop := IsComplexAnalyticEqPred104 fun _ _ _ o α C m => ∀ p (v : CoreArithmeticNs226 p) N A, ArtinGaloisNs636 m v.V p → 0 < N → 3 ∣ N → ConvexMeasureCellNs8 o α N A → m.SchemesCurvesNs856 v.V A →
  ∀ x x', IsMultiplicativeSpectrumPoint v C N 0 (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') ↔ ∃ s s' : ℂˣ, m.MatrixLinearNs774 v.V A (s • x) (s' • x')
def IsMatrixLinearLtPred26 : Prop := IsComplexAnalyticEqPred104 fun T _ _ o α C m => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ y y' u N A, σ ζ = ζ → C.SchemesCurvesNs244 σ y y' u → 0 < N → ConvexMeasureCellNs8 o α N A →
  m.ConvexMeasureSitesNs A → MatrixLinearNs774 (3 * N) (u (3 * N)) 1 → ∃ Φ, T.CoreArithmeticNs3736 σ Φ ∧ (∀ i, Φ (m.z i) = m.z i) ∧ (∀ f ∈ T.polynomial_rings_exists_lem A, ∀ g ∈ m.Γ, Φ (T.ρ g f) = T.ρ g (Φ f)) ∧
    ∀ x x' v, C.SchemesCurvesNs244 σ (IsConvexMeasureExistsPred2 o α x) (IsConvexMeasureExistsPred2 o α x') v → MatrixLinearNs774 (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) → T.CombinatoricsGraphNs820 σ Φ A x x'
def PolynomialRingsStruct36 : Prop := ∀ (D D' : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) (C' : D'.LinearRecurrenceNs6) σ d α y y' u, ArtinGaloisNs3002 D D' d α → σ (C'.ζ 3) = C'.ζ 3 → C.SchemesCurvesNs244 σ y y' u →
  MatrixLinearNs774 (3 * d ^ 2) (u (3 * d ^ 2)) 1 → ∃ v, C'.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y) (mvpoly_poly_eq_lem_4 α y') v ∧ CoreArithmeticNs2200 u v α α ∧
    ∀ Q : ℕ, 0 < Q → (∀ j, MatrixLinearNs774 (Q ^ j) (u (Q ^ j)) 1) → ∀ j, MatrixLinearNs774 (Q ^ j) (v (Q ^ j)) 1
def IsPolyDiffExistsPred : Prop := ∀ (D : PolynomialRingsNs280) y, D.CombinatoricsGraphNs366 y → ∀ A B : CoreArithmeticNs1920 D.n ℚ, (∀ a, MatrixLinearNs806.CoreArithmeticNs3214 D y a → A *ᵥ a = 0 ∧ B *ᵥ a = 0 ∧
  Commute A (ad D.L ℚ a) ∧ Commute B (ad D.L ℚ a)) → Commute A B
def CoreArithmeticNs1252 (V : ValuationSubring ℂ) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (Q : ℕ) (s : Finset ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := WittSubspaceNs1056 C y ∧
  ∀ σ, ArtinGaloisNs1728 V σ → (∀ a ∈ s, IsAlgebraic ℚ a → σ a = a) → ∃ u, C.SchemesCurvesNs244 σ y y u ∧ ∀ j, MatrixLinearNs774 (Q ^ j) (u (Q ^ j)) 1
def IsPrimeExistsPred40 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) y p (v : CoreArithmeticNs226 p), D.CombinatoricsGraphNs366 y → p.Prime → ∃ s, ∀ Q ∈ IsSumEqZeroPred4 D.n p, CoreArithmeticNs1252 v.V C Q s y
def IsMatrixLinearExistsPred532 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), IsPrimeValExistsPred4 fun p V => ∀ h y, WittSubspaceNs1056 C y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y →
  ∃ s, ∀ Q ∈ IsSumEqZeroPred4 D.n p, CoreArithmeticNs1252 V C Q s y
def PolynomialRingsNs1632 {p : ℕ} (v : CoreArithmeticNs226 p) {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : ℂ) : Prop := ∃ i, C.θ 3 y i ≠ 0 ∧
  (∀ j, C.θ 3 y j / C.θ 3 y i ∈ v.V) ∧ ∃ A ∈ C.𝒯 3, a = ∏ j ∈ A, C.θ 3 y j / C.θ 3 y i
def IsValExistsPred90 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ q, 0 < q ∧ IsPrimeValExistsPred4 fun p V => ∀ h, ∀ y ∈ D.X, ∀ a, PolynomialRingsNs1632 (p := p) ⟨V, h⟩ C y a →
  ∃ α b, ArtinGaloisNs3002 D D q α ∧ PolynomialRingsNs1632 ⟨V, h⟩ C (mvpoly_poly_eq_lem_4 α y) b ∧ V.valuation a ≤ V.valuation b ^ 2 ∧ (IsArtinGaloisExistsPred334 ⟨V, h⟩ C (mvpoly_poly_eq_lem_4 α y) → IsArtinGaloisExistsPred334 ⟨V, h⟩ C y)
def IsMatrixLinearExistsPred232 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∃ Q, 0 < Q ∧ IsPrimeValExistsPred4 fun p V => ∀ h s y, CoreArithmeticNs1252 V C Q s y → IsArtinGaloisExistsPred334 (p := p) ⟨V, h⟩ C y
def IsMatrixLinearEqPred664 : Prop := ∀ (T : CombinatoricsGraphNs618) (m : T.MatrixLinearNs1644), T.IsCompactAbsExistsPred2 → IsPrimeValExistsPred4 fun p V => ArtinGaloisNs636 m V p
def IsCoreArithmeticMemPred62 : Prop := ∀ (D : PolynomialRingsNs280), ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
def IsPolynomialRingsEqPred1582 : Prop := MatrixLinearNs2372.F.IsAbsExistsPred170 → F.IsAbsMemPred16 → F.CoreArithmeticNs2540 → IsCoreArithmeticMemPred62 → IsMatrixLinearEqPred1402 → IsPolyDiffExistsPred → IsPrimeExistsPred40
def IsPolynomialRingsEqPred416 : Prop := MatrixLinearNs2372.F.IsAbsExistsPred170 → F.CoreArithmeticNs2540 → F.IsAbsMemPred16 → IsMatrixExistsPred248 → IsMatrixLinearEqPred664 → ConvexMeasureStruct12 → IsIdealExistsPred12 → PolynomialRingsStruct424 → IsMatrixLinearEventuallyPred32 → IsPolynomialRingsIffPred54 → IsMatrixLinearLtPred26 → IsPrimeExistsPred40 → IsMatrixLinearExistsPred532
def IsCoreArithmeticEqPred2258 : Prop := H.IsIdealTotDegLtPred → PolySeparableInjStruct → IsMatrixExistsPred248 → IsMatrixLinearEventuallyPred32 → MvpolyPolyTotDegStruct32 → IsPolynomialRingsIffPred54 → IsValExistsPred90
def IsPolynomialRingsEqPred488 : Prop := MatrixLinearNs2372.F.IsAbsExistsPred170 → PolynomialRingsStruct36 → IsValExistsPred90 → IsMatrixLinearExistsPred232
def IsPolynomialRingsEqPred1590 : Prop := MatrixLinearNs2372.F.IsAbsExistsPred170 → F.IsAbsMemPred16 → IsCoreArithmeticMemPred62 → IsMatrixExistsPred248 → IsMatrixLinearEqPred664 → ConvexMeasureStruct12 → IsIdealExistsPred12 → IsSuppValExistsPred → IsPolynomialRingsIffPred40 → IsPolynomialRingsIffPred54 → IsPolynomialRingsIffPred14 → PolynomialRingsStruct36 → IsPrimeExistsPred40 → IsMatrixLinearExistsPred532 → IsMatrixLinearExistsPred232 → ∀ S, IsPrimeExistsPred136 S

end PureShimura.ConvexMeasureNs1604
