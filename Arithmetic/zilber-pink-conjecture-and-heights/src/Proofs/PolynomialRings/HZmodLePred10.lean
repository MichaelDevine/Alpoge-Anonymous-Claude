import Proofs.ArtinGalois.HAlgClosureLoc10
import Proofs.PolynomialRings.NIdealPrimeExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280
abbrev IsZmodLePred10 {n : ℕ} (γ : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n ℚ := γ.map Int.cast

def IsMvpolyPolyExistsPred248 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => (∀ x ∈ D.X, ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, eval (D.co D.y₀ (arithmeticAction γ x)) P = 0) → ∀ y ∈ D.X, eval (D.co D.y₀ y) P = 0) ∧
  ∀ W, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W → ∃ (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (U : MatrixLinearNs1520 D.n), B ⊆ W ∧ h ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ ∧
    (∃ y ∈ W, h y ≠ 0) ∧ (∀ y ∈ W, h y ≠ 0 → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B) ∧
    (∀ f f', D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    ∀ y ∈ B, D.CoreArithmeticNs236 U y ∧ B ⊆ D.submoduleAbsDef U y ∧ (∀ f, D.ComplexAnalyticNs154 f → (∀ᶠ x in nhdsWithin y B, f x = 0) → ∀ x ∈ B, f x = 0) ∧
      ∀ P : MvPolynomial (Fin D.n) ℂ, (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.submoduleAbsDef U y, eval (D.co D.y₀ x) P = 0
def IsNcardExistsPred28 : Prop := ∀ (D : PolynomialRingsNs280) (c : D.MatrixLinearNs1498), ∃ π : Fin 5 → CoreArithmeticNs1920 D.n ℚ, (∀ j, π 4 *ᵥ submoduleDef_248 (c.N j) = submoduleDef_248 (c.N j)) ∧
  (∀ a b, π a * π b = if a = b then π a else 0) ∧ ∑ a, π a = 1 ∧
  ∀ s : ℚ, 0 < s → D.MatrixLinearNs62 D (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a)
def IsExpNormExistsPred12 : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ c : D.MatrixLinearNs1498,
  ∃ C : ℝ, ∀ y ∈ c.set, Real.exp (-(C * (1 + ‖y‖))) ≤ normSumProdDef D θ 𝒯 y
def IsPolynomialRingsEqPred1388 : Prop := IsNcardExistsPred28 → IsExpNormExistsPred12 → IsIdealTotDegLtPred

variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6)
structure SchemesCurvesNs922 (k j l q Y : ℕ) (ζ : ℂ) (𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)) {m : ℕ} (b : Fin m → CoreArithmeticNs1920 D.n ℚ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  den : ∀ α ∈ 𝒜, MatrixLinearNs2350 D q α ∧ MatrixLinearNs2350 D q α⁻¹ ∧ ∀ a, D.ArtinGaloisNs1316 (3 * q ^ 2) (k * j) (b a α)
  polynomial_rings_eq_lem_5700 : ∀ α ∈ 𝒜, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * IsZmodLePred10 γ.1 ∈ 𝒜 ∧ IsZmodLePred10 γ.1 * α ∈ 𝒜 ∧ ∀ a, ∀ x ∈ D.X, b a (IsZmodLePred10 γ.1 * α) x = b a α x ∧
    b a α (arithmeticAction γ x) = D.detDef_26 (γ.1.map Int.cast) x ^ (k * j) * b a (α * IsZmodLePred10 γ.1) x
  galois_mem_lem_4 : ∀ σ x x' u, σ ζ = ζ → C.SchemesCurvesNs244 σ x x' u → ∀ α ∈ 𝒜, ∃ β ∈ 𝒜, (∃ x'' u'', C.SchemesCurvesNs244 σ (matrix_linear_eq_lem_120 D α x) x'' u'' ∧ CoreArithmeticNs2200 u u'' α β) ∧
    ∀ a i, σ (b a α x / C.θ 3 x i ^ j) = b a β x' / C.θ 3 x' i ^ j
  small : ∀ a, ∃ p : Polynomial (MvPolynomial (Fin (C.r 3)) ℤ), p.Monic ∧ p.natDegree ≤ Y ∧
    (∀ e, (p.coeff e).IsHomogeneous (j * (p.natDegree - e)) ∧ ∀ ν, |(p.coeff e).coeff ν| ≤ 2 ^ Y) ∧
    ∀ α ∈ 𝒜, ∀ x ∈ D.X, p.eval₂ (aeval (C.θ 3 x)).toRingHom (b a α x) = 0
  sep : ∀ U, D.CoreArithmeticNs236 U D.y₀ → ∀ α ∈ 𝒜, ∀ β ∈ 𝒜, ∀ x ∈ D.X, (∀ a, b a α x = b a β x) →
    ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ v ∈ U, β *ᵥ v = (IsZmodLePred10 δ.1 * α) *ᵥ v
  core : ∀ U, D.CoreArithmeticNs236 U D.y₀ → ∀ w : CoreArithmeticNs1920 D.n ℤ, IsCoprime w.det q →
    (∀ x, MatrixLinearNs774 (q ^ 2) (w * ad D.L ℤ x) (ad D.L ℤ (w *ᵥ x) * w)) →
    (∀ α ∈ 𝒜, ∀ v, submoduleDef_248 v ∈ U.map α.mulVecLin → ∃ v', (α * IsZmodLePred10 w * α⁻¹) *ᵥ submoduleDef_248 v = submoduleDef_248 v') →
      D.submoduleAbsDef U D.y₀ = D.X → ∀ v, submoduleDef_248 v ∈ U → ∀ i, (l : ℤ) ∣ (w *ᵥ v - v) i
def IsSubmoduleIffPred8 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ (c k j m : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ (∀ i, D.ArtinGaloisNs1316 3 k fun y => (S.C D).θ 3 y i) ∧
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)) (b : Fin m → _), l.Prime ∧ Z ≤ l ∧
    ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ SchemesCurvesNs922 (S.C D) k j l q (Z ^ c) ζ 𝒜 b
def IsPolynomialRingsEqPred922 : Prop := IsZetaLseriesExistsPred2 → IsMvpolyPolyExistsPred248 → IsPolyPrimeSeparableExistsPred → N.SumStruct4 → N.IsCardNormExistsPred6 → ∀ S, IsSubmoduleIffPred8 S
def IsPolynomialRingsEqPred28 : Prop := IsArtinGaloisExistsPred504 → IsMvpolyPolyDerivExistsPred10 → IsZetaLseriesExistsPred2 → IsMvpolyPolyExistsPred248 → IsIdealTotDegLtPred → ∀ S, IsLogHeightDiscrFinrankExistsPred30 S
def IsPolynomialRingsEqPred184 : Prop := IsArtinGaloisExistsPred504 → IsMvpolyPolyDerivExistsPred10 → IsAbsExistsPred70 → MvpolyPolyCoeffStruct26 → WittSubspaceNs26 → IsZetaLseriesExistsPred2 → IsFinrankExistsPred106 → IsMatrixLinearEqPred1402 → IsExpNormExistsPred12 → N.IsMvpolyPolyIdealExistsPred46 → N.IsValProdExistsPred2 → N.IsCardExistsPred54 →
  ∀ S, IsSubmoduleIffPred8 S → IsPolynomialRingsEqPred S → IsLogHeightFinrankLogExistsPred2 S
end PureShimura.H
