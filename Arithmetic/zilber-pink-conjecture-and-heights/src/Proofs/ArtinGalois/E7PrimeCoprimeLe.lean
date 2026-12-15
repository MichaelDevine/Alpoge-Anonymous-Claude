import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex NumberField PureShimura.PolynomialRingsNs606
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106)
open E (AlgClosureLoc10 CoreArithmeticNs1252 core_arithmetic_eq_lem_218)
open PureShimura.Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)

def IsPrimeCoprimeLePred4 : Prop := ∀ (D : PolynomialRingsNs280) (l M : ℕ), l.Prime → 3 ≤ M → M.Coprime l → ∀ α ∈ CoreArithmeticNs1252 D l M, ∀ ω ∈ W.IsMvpolyPolyExistsPred54 D, α * ω = ω * α
def SubmodulePrimeStruct2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (ω : F →+* CoreArithmeticNs1920 m ℚ) (l : ℕ) [Fact l.Prime] (ε : CoreArithmeticNs1920 m ℚ_[l]),
  (∀ b : 𝓞 F, ∃ A, ω b = matrixMatrixDef_106 A) → ε ∈ Submodule.span ℚ_[l] (core_arithmetic_eq_lem_218 '' Set.range ω) → ε * ε = ε → ArtinGaloisNs2372 1 ε
def IsDerivNormExistsPred6 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (l : ℕ) [Fact l.Prime] (h Z : IsPolynomialRingsEqPred490 n ℚ_[l]) (𝔰 : CoreArithmeticNs2466 n ℚ_[l]) (T lam : CoreArithmeticNs1920 n ℚ_[l]) (e : ℕ), 0 < e →
  abs_exists_lem L h = ⊤ → (∀ i, ∀ v ∈ wt L h i, lam *ᵥ v = ((l : ℚ_[l]) ^ e) ^ i • v) → MatrixLinearNs34 L T → (∀ a ∈ insert h (𝔰 : Set _), T *ᵥ a = a) →
  Z ∈ 𝔰 → IsNilpotent (ad L ℚ_[l] Z) → ∃ C : ℝ, ∀ ϑ, matrixDef_514 L ϑ → (∀ g ∈ ({ϑ, ϑ⁻¹} : Set _), g ∈ Algebra.adjoin ℚ_[l]
    (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ matrix_linear_prop_lem_2132 L 𝔰 ⊔ ⨆ i > 0, wt L h i))) → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ l ^ B →
    let g := IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ
    ArtinGaloisNs2372 C (g * T * g⁻¹)
def IsSubmoduleExistsPred16 : Prop := MatrixLinearStruct36 fun {n} L K _ I => ∃ h ∈ I, abs_exists_lem L h = ⊤ ∧ ∃ s : Finset (IsPolynomialRingsEqPred490 n K), (∀ a ∈ s, a ∈ I ∧ abs_exists_lem L a = ⊤ ∧
  ∀ b, matrix_linear_le_of_matrix_lem_2 L K h b = 0 → matrix_linear_le_of_matrix_lem_2 L K a b = 0) ∧ ∀ b ∈ I, matrix_linear_le_of_matrix_lem_2 L K h b = 0 → b ∈ Submodule.span K (s : Set _)
def IsSeparableExistsPred2 : Prop := MatrixLinearStruct36 fun {n} L K _ I => ∀ (A : CoreArithmeticNs1920 n K), ∀ x ∈ I, (minpoly K A).Separable → ad L K x ∈ Algebra.adjoin K {A} →
  ¬ I ≤ abs_exists_lem L x → ∃ T ∈ Algebra.adjoin K {ad L K x}, MatrixLinearNs34 L T ∧ IsOfFinOrder T ∧ (∀ v ∈ abs_exists_lem L x, T *ᵥ v = v) ∧
    ∀ 𝔫, Lie.Sub L 𝔫 → (∀ v, T *ᵥ v - v ∈ 𝔫) → I ≤ 𝔫
def PolynomialRingsStruct412 : Prop := ∀ (l : ℕ) [Fact l.Prime] (s : Finset (IsAbsIffPred30 l)), (∀ τ : IsAbsIffPred30 l ≃+* ℂ, ∀ c ∈ s, star (τ c) = τ c) →
  ∃ (L : AlgClosureLoc10) (_ : NumberField L) (_ : IsTotallyReal L) (_ : IsGalois ℚ L) (j : L →+* IsAbsIffPred30 l), ↑s ⊆ Set.range j
def MatrixLinearNs986 : Prop := ∀ n (L : MatrixMatrixSumStruct n), ∀ x ∈ matrix_linear_nonempty_lem_12 L, ∀ s : CoreArithmeticNs1920 n ℂ, sᵀ * matrix_linear_mem_lem_2370 L ℂ * s = matrix_linear_mem_lem_2370 L ℂ → Commute s (ad L ℂ (mvpoly_poly_eq_lem_10 x)) →
  Commute s (s.map star) → IsOfFinOrder s → s.map star = s
def IsLogPrimeCardNeZeroPred : Prop := ∀ (L : AlgClosureLoc10) (σ : ℂ ≃+* ℂ) (r : ℕ), FiniteDimensional ℚ L → 0 < r →
  ∃ (p : ℕ) (v : ArtinGaloisNs2550 p), ArtinGaloisNs1064.LinearRecurrenceNatNs8 v ∧ ¬ p ∣ r ∧ ∀ a ∈ L, v.σ a = σ a
def IsArtinGaloisEqPred1998 : Prop := E.PolynomialRingsMapsNs → ArtinGaloisNs1064.IsValIffPred16 → IsLogPrimeCardNeZeroPred
def IsArtinGaloisExistsPred306 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) k y (M : ℕ), C.ArtinGaloisNs846 k y → 0 < M → ∃ k' : AlgClosureLoc10, k ≤ k' ∧ C.ArtinGaloisNs846 k' y ∧
  ∀ u, E.CoreArithmeticNs92 C k' y u → MatrixLinearNs774 M (u M) 1
def IsAbsMemPred40 : Prop := ∀ (D : PolynomialRingsNs280) U y, D.ArtinGaloisNs1668 U y → E.IsMatrixLinearExistsPred124 D U → ∃ V x 𝔱, D.ConvexMeasureNs1540 V y ∧ (∀ a ∈ V, ∀ b ∈ U, ad D.L ℚ a *ᵥ b ∈ U) ∧
  x ∈ D.submoduleAbsDef V y ∧ D.ConvexMeasureNs1540 𝔱 x ∧ D.cen 𝔱 = 𝔱 ∧ 𝔱 ≤ V
end PureShimura.E7
