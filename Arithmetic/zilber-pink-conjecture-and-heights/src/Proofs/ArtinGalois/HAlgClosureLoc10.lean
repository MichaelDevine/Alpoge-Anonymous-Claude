import Proofs.ZetaLSeries.PureShimuraPolynomialRingsNs6

set_option autoImplicit false
noncomputable section
namespace PureShimura.H
open Matrix Complex MvPolynomial PureShimura.PolynomialRingsNs280 NumberField
abbrev AlgClosureLoc10 := IntermediateField ℚ ℂ
variable (D : PolynomialRingsNs280) {κ : Type} [Fintype κ]

def normSumProdDef (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (𝒯 : Finset (Finset κ)) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℝ := ∑ T ∈ 𝒯, ∏ i ∈ T, ‖θ y i‖ / ‖θ y‖
def matrix_linear_eq_lem_120 (α : CoreArithmeticNs1920 D.n ℚ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := α.map (Rat.cast : ℚ → ℝ) *ᵥ y
def MatrixLinearNs2350 (q : ℕ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := D.MatrixLinearNs62 D α ∧ ∀ i j, (α i j).den ∣ q

def CoreArithmeticNs3752 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ (k : ℕ) (B₀ : MatrixLinearNs718 D.L D.y₀), 0 < k ∧ IsFrame D.L D.y₀ D.y₀ B₀ ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ y ∈ D.X,
  ∀ g : CoreArithmeticNs1920 (matrixLinearDef_510 D.L D.y₀) ℂ, γ.1.map (Int.cast : ℤ → ℂ) * (D.e2 (D.co D.y₀ y) * of B₀) =
    D.e2 (D.co D.y₀ (arithmeticAction γ y)) * of B₀ * g → (S.C D).θ 3 (arithmeticAction γ y) = g.det ^ k • (S.C D).θ 3 y
def IsIdealTotDegLtPred : Prop := ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 → ∀ m : ℕ,
  ∃ (q : ℕ) (c : ℝ), 0 < q ∧ 0 < c ∧ ∀ y ∈ D.X, ∃ α, MatrixLinearNs2350 D q α ∧ c * normSumProdDef D θ 𝒯 y ≤ normSumProdDef D θ 𝒯 (matrix_linear_eq_lem_120 D α y) ^ m
def IsMvpolyPolyExistsPred74 : Prop := IsZetaLseriesLtPred2 fun D _ _ _ θ => ∀ W, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W → ∃ U y, ∃ B ⊆ W, y ∈ B ∧ D.CoreArithmeticNs236 U y ∧
  B ⊆ D.submoduleAbsDef U y ∧ (∀ f ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ, (∀ x ∈ B, f x = 0) → ∀ x ∈ W, f x = 0) ∧ ∀ P : MvPolynomial (Fin D.n) ℂ,
    (∀ x ∈ B, eval (D.co D.y₀ x) P = 0) → ∀ x ∈ D.submoduleAbsDef U y, eval (D.co D.y₀ x) P = 0

def IsPolyPrimeSeparableExistsPred : Prop := ∀ f : Polynomial ℤ, f.Monic → 0 < f.natDegree → (f.map (Int.castRingHom ℚ)).Separable → ∃ c : ℕ,
  ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l : ℕ) (a : ℤ), l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧
    |a| ≤ Z ^ c ∧ f.eval a ≠ 0 ∧ (l : ℤ) ∣ f.eval a
def IsMatrixLinearEqPred1546 : Prop := ∀ (σ A : Type) [Fintype σ] [DecidableEq σ] [CommRing A] (T : σ → A) (d : σ → Derivation ℤ A A) (𝔞 : Ideal A)
  (P : MvPolynomial σ ℤ) (ν : σ →₀ ℕ), (∀ i j, d i (T j) = if i = j then 1 else 0) → (∀ i, ∀ a ∈ 𝔞, d i a ∈ 𝔞) →
  aeval T P ∈ 𝔞 → ν.degree = P.totalDegree → (((∏ i, (ν i).factorial : ℕ) * P.coeff ν : ℤ) : A) ∈ 𝔞
def IsCardNcardAbsExistsPred : Prop := ∀ (h : ℕ → ℝ) (H a b C : ℝ) (i J : ℕ), 0 < J → 0 ≤ C → -a ≤ h 0 → h (J * i) ≤ b →
  (∀ j < J, H ≤ C * (h ((j + 1) * i) - h (j * i))) → H ≤ C * (a + b) / J

variable {D} (C : D.LinearRecurrenceNs6)
def IsMatrixLinearExistsPred296 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ (Z : ℕ) (N : ℤ), 2 ≤ Z → N ≠ 0 → |N| ≤ 2 ^ Z → ∃ (l q : ℕ) (𝒜 : Set (CoreArithmeticNs1920 D.n ℚ)),
  l.Prime ∧ Z ≤ l ∧ ¬ (l : ℤ) ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧ (∀ α ∈ 𝒜, MatrixLinearNs2350 D q α ∧ ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * γ.1.map Int.cast ∈ 𝒜) ∧
  (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, (∀ α ∈ 𝒜, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * γ.1.map Int.cast = δ.1.map Int.cast * α) → MatrixLinearNs774 l γ.1 1) ∧
  ∀ y ∈ D.X, ∀ i, ∃ (w : Fin ((S.C D).r 3) → ℕ) (e : ℕ) (P : Fin (e + 1) → MvPolynomial (Fin ((S.C D).r 3)) ℤ),
    (∀ j, w j ≤ Z ^ c) ∧ e ≤ Z ^ c ∧ (∀ j, (P j).IsHomogeneous (Z ^ c) ∧ ∀ ν, |(P j).coeff ν| ≤ 2 ^ Z ^ c) ∧
    aeval ((S.C D).θ 3 y) (P (Fin.last e)) ≠ 0 ∧ ∀ α ∈ 𝒜, ∀ x ∈ D.X, ∑ j : Fin (e + 1), aeval ((S.C D).θ 3 x) (P j) *
      (S.C D).θ 3 (matrix_linear_eq_lem_120 D α x) i ^ (j : ℕ) * (∑ a, w a * (S.C D).θ 3 (matrix_linear_eq_lem_120 D α x) a) ^ (e - j) = 0
def ArtinGaloisNs2700 (y : IsPolynomialRingsEqPred490 D.n ℝ) (O : ValuationSubring ℂ) : Prop := ∃ c₀, (∀ i, C.θ 3 y i / C.θ 3 y c₀ ∈ O) ∧ C.θ 3 y c₀ ≠ 0 ∧
  ∀ T ∈ C.𝒯 3, O.valuation (∏ i ∈ T, C.θ 3 y i / C.θ 3 y c₀) < 1
def CombinatoricsGraphNs72 (k : AlgClosureLoc10) [NumberField k] (y : IsPolynomialRingsEqPred490 D.n ℝ) (R : ℝ) : Prop := ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧
  ((p : ℤ) ∣ discr k ∨ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ ArtinGaloisNs2700 C y O)) → ∑ p ∈ s, Real.log p ≤ R
def GeneralPosition (k : AlgClosureLoc10) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := C.ArtinGaloisNs846 k y ∧ ∀ k', C.ArtinGaloisNs846 k' y → k ≤ k'
def IsLogHeightDiscrFinrankExistsPred30 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y (k : AlgClosureLoc10) [NumberField k] (R : ℝ), (S.C D).ArtinGaloisNs846 k y → CombinatoricsGraphNs72 (S.C D) k y R →
  (S.C D).PolynomialRingsNs56 k y ((Module.finrank ℚ k + 2) ^ c * (R + 1))
def IsLogHeightFinrankLogExistsPred2 (S : WittSubspaceNs1120) : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y (k : AlgClosureLoc10) [NumberField k] (N : ℕ) (η A : ℝ), GeneralPosition (S.C D) k y → D.CoreArithmeticNs2664 y N →
  (S.C D).PolynomialRingsNs56 k y η → Module.finrank ℚ k + Real.log (3 * N) + 2 ≤ A → CombinatoricsGraphNs72 (S.C D) k y (η / A + A ^ c) ∨
    ∃ (U : MatrixLinearNs1520 D.n) (X : ℕ), U ≠ ⊥ ∧ D.CoreArithmeticNs236 U y ∧ U ≤ D.submoduleDef_14 y ∧ D.SchemesCurvesNs30 U X ∧ (X : ℝ) ≤ A ^ c
def IsPolynomialRingsEqPred986 : Prop := IsArtinGaloisExistsPred504 → IsMvpolyPolyDerivExistsPred10 → MvpolyPolyCoeffStruct26 → IsZetaLseriesExistsPred2 → IsMvpolyPolyExistsPred74 → IsPolyPrimeSeparableExistsPred → ∀ S, CoreArithmeticNs3752 S → IsMatrixLinearExistsPred296 S
def IsArtinGaloisEqPred950 : Prop := IsArtinGaloisExistsPred504 → IsMvpolyPolyDerivExistsPred10 → MvpolyPolyCoeffStruct26 → ArtinGaloisStruct436 → IsZetaLseriesExistsPred2 → IsMvpolyPolyExistsPred74 → IsIdealTotDegLtPred → IsMatrixLinearEqPred1546 → IsCardNcardAbsExistsPred → ∀ S, CoreArithmeticNs3752 S → IsLogHeightDiscrFinrankExistsPred30 S
def IsArtinGaloisEqPred1830 : Prop := IsArtinGaloisExistsPred504 → IsMvpolyPolyDerivExistsPred10 → IsAbsExistsPred70 → MvpolyPolyCoeffStruct26 → WittSubspaceNs26 → IsMvpolyPolyExistsPred74 → IsZetaLseriesExistsPred2 → IsFinrankExistsPred106 → IsMatrixLinearEqPred1546 → ∀ S, IsMatrixLinearExistsPred296 S → IsPolynomialRingsEqPred S → IsLogHeightFinrankLogExistsPred2 S
def IsArtinGaloisEqPred492 : Prop := ∀ S, IsLogHeightDiscrFinrankExistsPred30 S → IsLogHeightFinrankLogExistsPred2 S → ComplexAnalyticNs108 S
end PureShimura.H
