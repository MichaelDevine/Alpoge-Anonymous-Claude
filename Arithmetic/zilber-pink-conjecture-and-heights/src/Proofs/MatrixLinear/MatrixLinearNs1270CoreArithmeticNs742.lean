import Proofs.CoreArithmetic.MatrixLinearNs1270PolyExistsPred2
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart5
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearLe
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1270MatrixLinearEqPart7
import Proofs.ArtinGalois.MatrixLinearNs1270FinrankCardExists

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1270
open Matrix BinaryPolynomial
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 artinGaloisDef_1040 artinGaloisDef_132 matrixMatrixDef_250 absDef_314)
open E (AlgClosureLoc10)

section
variable {D : PolynomialRingsNs280} {g : ℕ} (y : IsPolynomialRingsEqPred490 D.n ℝ) (U : MatrixLinearNs1520 D.n) (ρ : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ) (τ : ArtinGaloisNs1088 g) (i : AbelianHeightsNs14 g ℚ)
abbrev CoreArithmeticNs742 : Subalgebra ℚ (AbelianHeightsNs14 g ℚ) := Algebra.adjoin ℚ (insert i (ρ '' U))
abbrev MatrixLinearNs1248 : Subalgebra ℚ (AbelianHeightsNs14 g ℚ) := Subalgebra.centralizer ℚ (insert i (ρ '' U))
abbrev ArtinGaloisLocNs (K : Type) [Field K] [CharZero K] : Submodule K (IsPolynomialRingsEqPred490 D.n K) :=
  Submodule.span K ((fun (x : IsPolynomialRingsEqPred490 D.n ℚ) j => (x j : K)) '' U)
def PolynomialRingsNs1066 (m l : ℕ) [Fact l.Prime] : Set (AbelianHeightsNs14 g ℚ_[l]) := insert (matrix_linear_prop_lem_860 _ i)
  ((fun x => (m : ℚ_[l]) • coreArithmeticDef_1672 ρ _ x) '' {x ∈ ArtinGaloisLocNs U ℚ_[l] | ∀ j, x j ∈ PadicInt.subring l})
structure ArtinGaloisNs912 : Prop where
  dA : ∃ b b' : artinGaloisDef_1040 g × artinGaloisDef_1040 g → AbelianHeightsNs14 g ℚ, LinearRecurrenceNs14 (CoreArithmeticNs742 U ρ i).toSubmodule b b'
  matrix_linear_le_lem_1332 : ∀ a ∈ MatrixLinearNs1248 U ρ i, (∀ c ∈ MatrixLinearNs1248 U ρ i, (a * c).trace = 0) → a = 0
  artinGaloisDef_92 : ∀ b ∈ MatrixLinearNs1248 U ρ i, matrix_linear_prop_lem_860 ℝ b * artinGaloisDef_132 τ = artinGaloisDef_132 τ * matrix_linear_prop_lem_860 ℝ b ∧ matrix_linear_le_lem_12 b ∈ MatrixLinearNs1248 U ρ i
  subsetLogPrice : ∀ (m l : ℕ) [Fact l.Prime], 0 < m → Algebra.adjoin ℚ_[l] (PolynomialRingsNs1066 U ρ i m l) = mvpoly_poly_card_le_lem_30 ℚ_[l] (CoreArithmeticNs742 U ρ i)
structure ArtinGaloisNs636 (m M : ℕ) : Prop where
  un : CoreArithmeticNs1252 y U ρ τ i
  pos : 0 < m
  int : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ PolynomialRingsNs1066 U ρ i m l, x ∈ matrixPrimeDef_6 l
  schemes_curves_prop_lem_1272 : ∀ (l : ℕ) [Fact l.Prime], l ∣ M → ∀ ⦃x⦄, x ∈ AlgClosureLoc6 (PolynomialRingsNs1066 U ρ i m l) → x ∈ matrixPrimeDef_6 l
structure CoreArithmeticNs3204 where
  τ : ArtinGaloisNs1088 g
  ρ' : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ
  γ : (AbelianHeightsNs14 g ℚ)ˣ
  V : ∀ (l : ℕ) [Fact l.Prime], (AbelianHeightsNs14 g ℚ_[l])ˣ
  w : ∀ (l : ℕ) [Fact l.Prime], (CoreArithmeticNs1920 D.n ℚ_[l])ˣ
  re : Real D U ρ' y τ
  en : ∀ b ∈ MatrixLinearNs1248 U ρ i, matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) * artinGaloisDef_132 τ = artinGaloisDef_132 τ * matrix_linear_prop_lem_860 ℝ (γ.1 * b * γ⁻¹.1) ∧
    matrix_linear_le_lem_12 (γ.1 * b * γ⁻¹.1) = γ.1 * matrix_linear_le_lem_12 b * γ⁻¹.1
  int : ∀ (l : ℕ) [Fact l.Prime], ((V l).1 ∈ matrixPrimeDef_6 l ∧ (V l)⁻¹.1 ∈ matrixPrimeDef_6 l) ∧ (w l).1 ∈ matrixPrimeDef_6 l ∧ (w l)⁻¹.1 ∈ matrixPrimeDef_6 l
  vb : ∀ (l : ℕ) [Fact l.Prime], ∀ b ∈ MatrixLinearNs1248 U ρ i, (V l).1 * matrix_linear_prop_lem_860 _ b = matrix_linear_prop_lem_860 _ (γ.1 * b * γ⁻¹.1) * (V l).1
  valDef_38 : ∀ (l : ℕ) [Fact l.Prime], ∀ x ∈ ArtinGaloisLocNs U ℚ_[l], ((w l).1 *ᵥ x ∈ ArtinGaloisLocNs U ℚ_[l] ∧ (w l)⁻¹.1 *ᵥ x ∈ ArtinGaloisLocNs U ℚ_[l]) ∧
    (V l).1 * coreArithmeticDef_1672 ρ _ x = coreArithmeticDef_1672 ρ' _ ((w l).1 *ᵥ x) * (V l).1
def IsMatrixLinearMemPred8 (r : ℕ) : Prop := ∀ a ∈ LinearRecurrenceNs142 (CoreArithmeticNs742 U ρ i), ∀ z ∈ spectrum ℂ (matrix_linear_prop_lem_860 ℂ a), ArtinGaloisNs1938 r z
variable {y U ρ i} (c₁ c₂ : CoreArithmeticNs3204 y U ρ i)
def MatrixLinearNs442 {K : Type} [Field K] [CharZero K] (φ : AbelianHeightsNs14 g K) : Prop := (∀ x ∈ U, φ * matrix_linear_prop_lem_860 K (c₁.ρ' x) = matrix_linear_prop_lem_860 K (c₂.ρ' x) * φ) ∧
  ∀ b ∈ MatrixLinearNs1248 U ρ i, φ * matrix_linear_prop_lem_860 K (c₁.γ.1 * b * c₁.γ⁻¹.1) = matrix_linear_prop_lem_860 K (c₂.γ.1 * b * c₂.γ⁻¹.1) * φ
def MatrixLinearNs26 (T φ : AbelianHeightsNs14 g ℚ) : Prop := MatrixLinearNs442 c₁ c₂ φ ∧ ∀ ψ, MatrixLinearNs442 c₂ c₁ ψ → (ψ * φ).trace = (ψ * T).trace
def IsPrimeExistsPred206 (l : ℕ) [Fact l.Prime] : Prop := ∃ χ : (AbelianHeightsNs14 g ℚ_[l])ˣ, MatrixLinearNs442 c₁ c₂ χ.1 ∧ χ.1 ∈ matrixPrimeDef_6 l ∧ χ⁻¹.1 ∈ matrixPrimeDef_6 l
end
def SchemesCurvesStruct138 (P : ∀ {D : PolynomialRingsNs280} {g : ℕ}, IsPolynomialRingsEqPred490 D.n ℝ → MatrixLinearNs1520 D.n → (IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ) → ArtinGaloisNs1088 g → AbelianHeightsNs14 g ℚ → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) g, ∃ c : ℕ, ∀ y U ρ τ i, @P D g y U ρ τ i c

def IsMatrixLinearMemPred40 : Prop := ∀ (D : PolynomialRingsNs280) g U ρ y (τ : ArtinGaloisNs1088 g), Real D U ρ y τ → ∀ x ∈ matrixLinearDef_666 U,
  (coreArithmeticDef_1672 ρ ℝ x)ᵀ * matrixMatrixDef_250 τ = -(matrixMatrixDef_250 τ * coreArithmeticDef_1672 ρ ℝ (L.matrixDef_210 D.L y *ᵥ x)) ∧
    artinGaloisDef_132 τ * coreArithmeticDef_1672 ρ ℝ x - coreArithmeticDef_1672 ρ ℝ x * artinGaloisDef_132 τ = (2 : ℝ) • coreArithmeticDef_1672 ρ ℝ (ad D.L ℝ y *ᵥ x)
def IsMatrixLinearEqPred1190 : Prop := SchemesCurvesStruct138 fun y U ρ τ i _ => CoreArithmeticNs1252 y U ρ τ i → ArtinGaloisNs912 U ρ τ i
def IsMatrixLinearExistsPred54 : Prop := SchemesCurvesStruct138 fun {D g} y U ρ τ i _ => CoreArithmeticNs1252 y U ρ τ i → ∀ ρ' (τ' : ArtinGaloisNs1088 g) i', Real D U ρ' y τ' → i' * i' = -1 →
  (∀ x ∈ U, i' * ρ' x = ρ' x * i') → ∃ α : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ, α 1 = 1 ∧ α i = i' ∧ (∀ x ∈ U, α (ρ x) = ρ' x) ∧
    ∀ a ∈ CoreArithmeticNs742 U ρ i, ∀ b ∈ CoreArithmeticNs742 U ρ i, α (a * b) = α a * α b
def IsMatrixLinearEqPred82 : Prop := SchemesCurvesStruct138 fun y U ρ τ i _ => CoreArithmeticNs1252 y U ρ τ i → ∀ r, IsMvpolyPolyPropPred34 U ρ r → IsMatrixLinearMemPred8 U ρ i (2 * r)
def IsCardExistsPred140 : Prop := SchemesCurvesStruct138 fun {_ g} y U ρ τ i m => CoreArithmeticNs1252 y U ρ τ i → ∀ M, 0 < M →
  ∃ ρ', ∃ τ' : ArtinGaloisNs1088 (4 * Fintype.card (artinGaloisDef_1040 g)), ∃ i', ArtinGaloisNs636 y U ρ' τ' i' m M ∧ ∀ r, IsMvpolyPolyPropPred34 U ρ r → IsMvpolyPolyPropPred34 U ρ' r
def IsPolyIdealAbsExistsPred (S : WittSubspaceNs1120) : Prop := SchemesCurvesStruct138 fun {D _} y U ρ τ i c => CoreArithmeticNs1252 y U ρ τ i → ∀ k, (S.C D).ArtinGaloisNs846 k y → ∃ k₁ : AlgClosureLoc10, k ≤ k₁ ∧
  FiniteDimensional ℚ k₁ ∧ Module.finrank ℚ k₁ ≤ c * Module.finrank ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₁, σ a = a) →
    ∃ (d : CoreArithmeticNs3204 y U ρ i) (v : _), MatrixLinearNs2372.SchemesCurvesNs244 σ τ d.τ v
def IsPolynomialRingsIffPred : Prop := SchemesCurvesStruct138 fun {D _} y U ρ τ i c => ∀ m M N, ArtinGaloisNs636 y U ρ τ i m M → D.SchemesCurvesNs30 U N → ∀ (c₁ c₂ : CoreArithmeticNs3204 y U ρ i) (l : ℕ)
  [Fact l.Prime], ¬l ∣ c.factorial * m * N → ∀ T, MatrixLinearNs2716 T → ∃ φ, MatrixLinearNs26 c₁ c₂ T φ ∧ matrix_linear_prop_lem_860 ℚ_[l] φ ∈ matrixPrimeDef_6 l
def CardStruct2 : Prop := SchemesCurvesStruct138 fun {_ g} y U ρ τ i c => CoreArithmeticNs1252 y U ρ τ i → ∃ f : CoreArithmeticNs3204 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ →
  (∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 c₁ c₂ φ.1) ∧ ∀ φ, MatrixLinearNs442 c₁ c₂ φ → matrix_linear_prop_lem_860 ℝ φ * artinGaloisDef_132 c₁.τ = artinGaloisDef_132 c₂.τ * matrix_linear_prop_lem_860 ℝ φ
def MatrixLinearNs1156 : Prop := SchemesCurvesStruct138 fun {_ g} y U ρ τ i c => ∀ m M, ArtinGaloisNs636 y U ρ τ i m M → ∀ (l : ℕ) [Fact l.Prime], l ∣ M →
  (∃ f : CoreArithmeticNs3204 y U ρ i → Fin c, ∀ c₁ c₂, f c₁ = f c₂ → (∃ φ : (AbelianHeightsNs14 g ℚ)ˣ, MatrixLinearNs442 c₁ c₂ φ.1) → IsPrimeExistsPred206 c₁ c₂ l) ∧
    ∀ r, IsMatrixLinearMemPred8 U ρ i r → ∀ (c₁ c₂ : CoreArithmeticNs3204 y U ρ i) T φ, IsPrimeExistsPred206 c₁ c₂ l → MatrixLinearNs2716 T → MatrixLinearNs26 c₁ c₂ T φ →
      matrix_linear_prop_lem_860 ℚ_[l] (((c.factorial * r : ℕ) : ℚ) • φ) ∈ matrixPrimeDef_6 l

end PureShimura.MatrixLinearNs1270
