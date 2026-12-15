import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.MatrixLinear.MatrixLinearNs1342CoreArithmeticNs2402
import Proofs.MatrixLinear.MCoreArithmeticNs42
import Proofs.ArtinGalois.CoreArithmeticNs3762CoreArithmeticNs226
import Proofs.ArtinGalois.CoreArithmeticNs1450CoreArithmeticNs3170

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix MvPolynomial
open PureShimura.Lie (MatrixLinearNs946 CombinatoricsGraphNs366 CoreArithmeticNs40 matrixMatrixDef_34 IsAbsLePred64 IsMatrixLinearExistsPred280)
open PureShimura.Top (CoreArithmeticNs2402 CoreArithmeticNs228 SchemesCurvesNs922 ConvexMeasureNs1308)
open PureShimura.W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6 MatrixStruct80 ArtinGaloisNs2300)
abbrev Sc := ℕ → ℕ
abbrev LinearRecurrenceNs94 := ℂ ≃+* ℂ
abbrev MatrixLinearNs942 (r : ℕ) := Matrix (Fin r) (Fin r) ℤ
def IsMatrixLinearEqPred1954 (X : Sc → Prop) : Prop := ∀ F, PolynomialRingsNs712 F → X (IsCombinatoricsGraphLePred60 F)

section
variable (R : ℕ) {n : ℕ}
def LinearRecurrenceNs128 {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, PolynomialRingsNs410 R (x i)
def CoreArithmeticNs3798 {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, PolynomialRingsNs410 R (M i j)
def PolynomialRingsNs1906 (L : MatrixMatrixSumStruct n) : Prop := ContainsSpecialLinear R ∧ ConvexMeasurePermNs L R
def WittSubspaceNs628 (U : MatrixLinearNs1520 n) : Prop := U ≤ Submodule.span ℚ {x ∈ U | LinearRecurrenceNs128 R x}
def PolynomialRingsNs90 (E : CoreArithmeticNs2402) : Prop := E ≤ IntermediateField.adjoin ℚ {z ∈ E | PolynomialRingsNs410 R z}
def IsMultiplicativeSpectrumPoint {L : MatrixMatrixSumStruct n} {J E r U} {A : MatrixLinearNs942 r} (P : MatrixLinearNs946 L J E A U) : Prop := PolynomialRingsNs90 R E ∧ ∀ i, LinearRecurrenceNs128 R (P.e i) ∧ LinearRecurrenceNs128 R (P.f i)
def MatrixLinearNs1250 {L : MatrixMatrixSumStruct n} {J E} {ι : Type} [Fintype ι] [DecidableEq ι] (Q : LT.M.CoreArithmeticNs42 L J E ι) : Prop :=
  Fintype.card ι ≤ R ∧ LinearRecurrenceNs128 R Q.h ∧ ∀ k, CoreArithmeticNs3798 R (Q.ρ (Pi.single k 1))
variable (D : PolynomialRingsNs280)
def ArtinGaloisNs708 (E : CoreArithmeticNs2402) (P : CoreArithmeticNs228 D E → Prop) : Prop := ArtinGaloisNs818 D R ∧ PolynomialRingsNs90 R E ∧ ∃ p : CoreArithmeticNs228 D E, P p ∧ ∀ j, IsMultiplicativeSpectrumPoint R (p.P j)
def ArtinGaloisNs1640 (U₀ : MatrixLinearNs1520 D.n) : Prop := WittSubspaceNs628 R U₀ ∧ Top.PolynomialRingsNs232 D U₀ ∧ ∃ E, ArtinGaloisNs708 R D E CoreArithmeticNs228.CoreArithmeticNs186 ∧
  ∃ r ≤ R, r.Prime ∧ 3 < r ∧ ConvexMeasureNs1308 r (Module.finrank ℚ U₀) E
def ArtinGaloisNs1596 : Prop := ArtinGaloisNs818 D R ∧ ∃ J ∈ D.X, ∃ (E : _) (r : ℕ) (A : MatrixLinearNs942 r) (P : MatrixLinearNs946 D.L J E A ⊤), CombinatoricsGraphNs366 E ∧ P.Full ∧ Aᵀ = A ∧ 2 ≤ r ∧ IsMultiplicativeSpectrumPoint R P
def ArtinGaloisNs1806 (c : IsPolynomialRingsEqPred490 D.n ℝ) (𝔱 : MatrixLinearNs1520 D.n) : Prop := ArtinGaloisNs818 D R ∧ CoreArithmeticNs3762.ContainsSpecialLinear D c 𝔱 ∧ WittSubspaceNs628 R 𝔱 ∧ LinearRecurrenceNs128 R c
def ArtinGaloisNs3176 (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : Prop := CoreArithmeticNs3740.CutOutInWeight D y t ∧ ArtinGaloisNs1596 R D ∧ LinearRecurrenceNs128 R y ∧ ∀ i, MatrixLinearNs1734 R (t i)
def ArtinGaloisNs1778 (t : CoreArithmeticNs1920 D.n ℚ) (H : PolynomialRingsNs280) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (c : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := MatrixStruct80 D t H φ c ∧ ArtinGaloisNs818 H R ∧ MatrixLinearNs1734 R φ ∧ LinearRecurrenceNs128 R c
variable {D} {m k : ℕ} (ρ : Fin D.n → CoreArithmeticNs1920 m ℚ) (ψ a : CoreArithmeticNs1920 m ℚ)
def ArtinGaloisNs2990 (y : IsPolynomialRingsEqPred490 D.n ℝ) (φ : Matrix (Fin D.n) (Fin k) ℚ) (e : CoreArithmeticNs1920 m ℚ) : Prop := CoreArithmeticNs3740.CoreArithmeticNs466 ρ ψ a y φ e ∧ MatrixLinearNs1734 R e ∧
  ∃ Ψ : CoreArithmeticNs1920 m (MvPolynomial (Fin m × Fin m) ℚ), (∀ i j, PolynomialRingsNs8 R (Ψ i j)) ∧ ∀ g G : CoreArithmeticNs1920 m ℂ, G = Ψ.map (aeval fun i => g i.1 i.2) →
    gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * g = polynomial_rings_eq_of_matrix_lem_166 ψ → g * (1 - polynomial_rings_eq_of_matrix_lem_166 e) = 1 - polynomial_rings_eq_of_matrix_lem_166 e → (∀ c ∈ ConvexMeasureCellNs6 ρ a φ, polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e * g = g * (polynomial_rings_eq_of_matrix_lem_166 e * c * polynomial_rings_eq_of_matrix_lem_166 e)) →
    (∀ p ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → G = 1) ∧ G * polynomial_rings_eq_of_matrix_lem_166 e = g * polynomial_rings_eq_of_matrix_lem_166 e ∧
      Gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * G = polynomial_rings_eq_of_matrix_lem_166 ψ ∧ (∀ c ∈ ConvexMeasureCellNs6 ρ a φ, c * G = G * c) ∧ (∀ x, ∃ x', G * matrix_linear_eq_lem_5424 ρ x = matrix_linear_eq_lem_5424 ρ x' * G) ∧
      ∀ x, ∃ x', G * matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) = matrix_linear_eq_lem_5424 ρ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x') * G
structure ArtinGaloisNs1400 (y : IsPolynomialRingsEqPred490 D.n ℝ) (z : CoreArithmeticNs1920 m ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (e : Fin 2 → CoreArithmeticNs1920 m ℚ) : Prop where
  matrix_linear_eq_lem_14106 : ArtinGaloisNs2300 ρ ψ a y z t e ∧ ArtinGaloisNs3176 R D y t
  sz : m ≤ R ∧ (∀ i, MatrixLinearNs1734 R (ρ i)) ∧ MatrixLinearNs1734 R ψ ∧ MatrixLinearNs1734 R a ∧ CoreArithmeticNs3798 R z ∧ ∀ i, MatrixLinearNs1734 R (e i)
  sub : ∀ i, ∃ H φ c y' t', ArtinGaloisNs1778 R D (t i) H φ c ∧ ArtinGaloisNs3176 R H y' t' ∧ ∀ j, ∃ H' φ' c' e', ArtinGaloisNs1778 R H (t' j) H' φ' c' ∧ e' * e i = e' ∧
    (∀ b ∈ ConvexMeasureCellNs6 ρ a φ, b * polynomial_rings_eq_of_matrix_lem_166 e' = polynomial_rings_eq_of_matrix_lem_166 e' * b) ∧ ArtinGaloisNs2990 R ρ ψ a (coreArithmeticDef_224 φ y' + c) (φ * φ') e'
variable (D)
def ArtinGaloisNs842 (y : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) : Prop := ∃ m ρ ψ a z e, ArtinGaloisNs1400 (m := m) R ρ ψ a y z t e
def ArtinGaloisNs72 : Prop := ∃ y t, ArtinGaloisNs842 R D y t
end
variable (F : Sc)

def SumStruct4 : Prop := ∀ R (σ τ : Type) [Fintype σ] (M : Matrix τ σ ℂ) (b : τ → ℂ) (E : CoreArithmeticNs2402), ContainsSpecialLinear R → Fintype.card σ ≤ R → CoreArithmeticNs3798 R M → LinearRecurrenceNs128 R b →
  ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ LinearRecurrenceNs128 (F R) y ∧ ∀ j, y j ∈ E}) ∧
    ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ LinearRecurrenceNs128 (F R) y ∧ ∀ j, y j ∈ E) ∧
  ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ LinearRecurrenceNs128 (F R) y
def CoreArithmeticNs3092 : Prop := ∀ (D : PolynomialRingsNs280) R (U V : MatrixLinearNs1520 D.n), PolynomialRingsNs1906 R D.L → (core_arithmetic_le_lem U ≤ Submodule.span ℂ {x ∈ core_arithmetic_le_lem U | LinearRecurrenceNs128 R x} → WittSubspaceNs628 (F R) U) ∧
  ((∀ x, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → WittSubspaceNs628 (F R) U) ∧ (∀ y, D.CombinatoricsGraphNs366 y → LinearRecurrenceNs128 R y → WittSubspaceNs628 (F R) (D.submoduleDef_14 y)) ∧ (WittSubspaceNs628 R U → (WittSubspaceNs628 R V → WittSubspaceNs628 (F R) (U ⊓ V)) ∧
    WittSubspaceNs628 (F R) (D.cen U) ∧ WittSubspaceNs628 (F R) (D.deriv_sum_eq_of_coeff_lem U) ∧ (∀ N, D.SchemesCurvesNs30 U N → ∃ N' ≤ F R, D.SchemesCurvesNs30 U N') ∧ (∀ y, D.ConvexMeasureNs1540 U y → U ≤ D.cen U → LinearRecurrenceNs128 (F R) y) ∧
    ∃ (m : ℕ) (φ : Matrix (Fin D.n) (Fin m) ℤ), φ.rank = m ∧ CoreArithmeticNs3798 (F R) φ ∧ ∀ x, submoduleDef_248 x ∈ U ↔ ∃ y, x = φ *ᵥ y)
def MvpolyPolyStruct108 : Prop := ∀ (D : PolynomialRingsNs280) R k N (j : IsPolynomialRingsEqPred490 D.n ℚ →ₗ[ℚ] CoreArithmeticNs1920 k ℂ) (v : Fin N → IsPolynomialRingsEqPred490 D.n ℚ), ContainsSpecialLinear R → k ≤ R → N ≤ R → Function.Injective j →
  (∀ x y, j (ad D.L ℚ x *ᵥ y) = j x * j y - j y * j x) → ⊤ ≤ Submodule.span ℚ (Set.range v) → (∀ a, CoreArithmeticNs3798 R (j (v a))) →
  let Λ := Submodule.span ℤ (Set.range v)
  ∃ (D' : PolynomialRingsNs280) (β : _) (β' : _), D'.MatrixLinearNs62 D β ∧ D.MatrixLinearNs62 D' β' ∧ β * β' = 1 ∧ coreArithmeticDef_224 β D'.y₀ = D.y₀ ∧ PolynomialRingsNs1906 (F R) D'.L ∧
    (∀ x, CoreArithmeticNs3798 R (j x) → LinearRecurrenceNs128 (F R) (β' *ᵥ x)) ∧ (∀ i, CoreArithmeticNs3798 (F R) (j (β *ᵥ Pi.single i 1))) ∧
    ((∀ x ∈ Λ, ∀ y ∈ Λ, ad D.L ℚ x *ᵥ y ∈ Λ) → ∀ x, x ∈ Λ ↔ ∃ z, x = β *ᵥ submoduleDef_248 z)
def IsComplexAnalyticExistsPred34 : Prop := ∀ (D D' : PolynomialRingsNs280) β J E r (A : MatrixLinearNs942 r) U (P : MatrixLinearNs946 D.L J E A U), D.MatrixLinearNs62 D' β →
  ∃ P' : MatrixLinearNs946 D'.L (coreArithmeticDef_224 β J) E A (U.map β.mulVecLin), P'.μ = P.μ ∧ (P.Full → P'.Full) ∧ ∀ i, P'.e i = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ P.e i ∧ P'.f i = polynomial_rings_eq_of_matrix_lem_166 β *ᵥ P.f i

def ArtinGaloisNs2522 : Prop := ∀ (D : PolynomialRingsNs280) R J E r (A : MatrixLinearNs942 r) U (P : MatrixLinearNs946 D.L J E A U), PolynomialRingsNs1906 R D.L → J ∈ D.X → CombinatoricsGraphNs366 E → IsMultiplicativeSpectrumPoint R P →
  r ≤ D.n ∧ LinearRecurrenceNs128 (F R) P.c ∧ WittSubspaceNs628 (F R) U ∧ (J ∈ matrixLinearDef_666 U → LinearRecurrenceNs128 (F R) J)
def IsPolynomialRingsEqPred18 : Prop := ∀ (D : PolynomialRingsNs280) R J E r (A : MatrixLinearNs942 r) U (P : MatrixLinearNs946 D.L J E A U) 𝔱 E₀, PolynomialRingsNs1906 R D.L → D.ConvexMeasureNs1540 𝔱 J → D.cen 𝔱 = 𝔱 → WittSubspaceNs628 R 𝔱 → PolynomialRingsNs90 R E₀ →
  (∀ a ∈ 𝔱, ∀ i, ∃ l ∈ E₀, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) *ᵥ P.e i = l • P.e i) →
  ∃ P' : MatrixLinearNs946 D.L J E₀ A U, IsMultiplicativeSpectrumPoint (F R) P' ∧ P'.μ = P.μ ∧ ∀ i, ∃ l : ℂ, P'.e i = l • P.e i ∧ P.f i = l • P'.f i
def IsValExistsPred30 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → Top.IsMvpolyPolyMvpolyExistsPred18 D → (∃ 𝔱, ArtinGaloisNs1806 (F R) D D.y₀ 𝔱) ∧ (∀ 𝔱, CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱 → ArtinGaloisNs1806 (F R) D D.y₀ 𝔱) ∧
  (∃ E, ArtinGaloisNs708 (F R) D E CoreArithmeticNs228.CoreArithmeticNs186) ∧ ∀ E (p : CoreArithmeticNs228 D E), p.CoreArithmeticNs186 → 0 < D.n → ArtinGaloisNs708 (F R) D E CoreArithmeticNs228.CoreArithmeticNs186
def MatrixLinearNs1186 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → MatrixLinearNs1698 (F R) (· ∈ D.X)
def IsFinrankNcardAbsLePred8 : Prop := ∀ (D : PolynomialRingsNs280) R (O : Set (IsPolynomialRingsEqPred490 D.n ℝ)), ArtinGaloisNs818 D R → IsOpen O → MatrixLinearNs1698 R (· ∈ O) → (O ∩ D.X).Nonempty →
  ∃ y ∈ O, ∃ 𝔱, D.ConvexMeasureNs1540 𝔱 y ∧ D.cen 𝔱 = 𝔱 ∧ WittSubspaceNs628 (F R) 𝔱 ∧ LinearRecurrenceNs128 (F R) y
def IsMatrixLinearExistsPred480 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → Lie.ConvexMeasureNs18 D.L → ∃ J ∈ D.X, ∃ E r A, CombinatoricsGraphNs366 E ∧ ∃ P : MatrixLinearNs946 D.L J E (r := r) A ⊤,
  (∀ σ, IsAbsLePred64 A (P.μ σ)) ∧ IsMultiplicativeSpectrumPoint (F R) P ∧ LinearRecurrenceNs128 (F R) J
def IsMatrixLinearEqPred658 (Q : ∀ (D : PolynomialRingsNs280) (E : CoreArithmeticNs2402) {r : ℕ} (A : MatrixLinearNs942 r), MatrixLinearNs946 D.L D.y₀ E A ⊤ → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) E r (A : MatrixLinearNs942 r) (P : MatrixLinearNs946 D.L D.y₀ E A ⊤) R, ArtinGaloisNs818 D R → CombinatoricsGraphNs366 E → IsMultiplicativeSpectrumPoint R P → Q D E A P R
def IsMatrixLinearNeZeroPred4 : Prop := IsMatrixLinearEqPred658 fun D E _ A P R => P.Full → ∀ (σ₀ : LinearRecurrenceNs94) i, ∃ J ∈ D.X, ∃ P' : MatrixLinearNs946 D.L J E A ⊤, P'.Full ∧ IsMultiplicativeSpectrumPoint (F R) P' ∧ LinearRecurrenceNs128 (F R) J ∧
  (∀ j, P'.μ σ₀ j = P.μ σ₀ j - A j i * P.μ σ₀ i) ∧ ∀ σ, ¬ LT.A.CoreArithmeticNs226 E σ σ₀ → P'.μ σ = P.μ σ
def PolynomialRingsStruct36 : Prop := IsMatrixLinearEqPred658 fun D E r A P R => P.Full → ∀ μ : LinearRecurrenceNs94 → Fin r → ℤ, (∀ σ, IsMatrixLinearExistsPred280 A (P.μ σ) (μ σ)) →
  (∀ σ σ', (∀ a ∈ E, σ' a = star (σ a)) → μ σ' = -μ σ) → ∃ J ∈ D.X, ∃ P' : MatrixLinearNs946 D.L J E A ⊤, P'.Full ∧ P'.μ = μ ∧ IsMultiplicativeSpectrumPoint (F R) P' ∧ LinearRecurrenceNs128 (F R) J
def IsComplexAnalyticEqPred108 : Prop := ∀ F, PolynomialRingsNs712 F → IsMatrixLinearNeZeroPred4 F → PolynomialRingsStruct36 (artinGaloisDef (IsCombinatoricsGraphLePred60 F))
def IsMatrixExistsPred210 : Prop := IsMatrixLinearEqPred658 fun D E' _ A P' R => ∀ E, CombinatoricsGraphNs366 E → E' ≤ E → PolynomialRingsNs90 R E → ∃ (D' : PolynomialRingsNs280) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), ArtinGaloisNs818 D' (F R) ∧
  CoreArithmeticNs3798 (F R) φ ∧ CoreArithmeticNs40 D'.L D.L φ ∧ D'.y₀ = matrixMatrixDef_34 φ *ᵥ D.y₀ ∧
  (⊤ ≤ Submodule.span ℚ {v | ∃ ω ∈ W.IsMvpolyPolyExistsPred54 D', ∃ x, v = ω *ᵥ φ.map (Int.cast : ℤ → ℚ) *ᵥ x}) ∧
  ∃ P : MatrixLinearNs946 D'.L D'.y₀ E A ⊤, P.Full ∧ P.μ = P'.μ ∧ IsMultiplicativeSpectrumPoint (F R) P
def IsMatrixLinearExistsPred598 : Prop := IsMatrixLinearEqPred658 fun D E r A P R => Lie.Ab A (Set.range P.μ) → ∃ s : Finset (Fin r → ℤ), s.Nonempty ∧ ∃ Q : LT.M.CoreArithmeticNs42 D.L D.y₀ E s, MatrixLinearNs1250 (F R) Q
def IsArtinGaloisExistsPred562 : Prop := IsMatrixLinearEqPred658 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, SchemesCurvesNs922 D D' α 0 ∧ MatrixLinearNs1734 (F R) α ∧ ArtinGaloisNs708 (F R) D' E fun _ => True
def IsPolynomialRingsExistsPred364 : Prop := IsMatrixLinearEqPred658 fun D _ _ A P R => D.y₀ = 0 ∨ Lie.Ab A (Set.range P.μ) → ∃ g ≤ F R, ∃ m ≤ F R, ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m,
  (∀ i, MatrixLinearNs1734 (F R) (c.ρ i)) ∧ (∀ i, MatrixLinearNs1734 (F R) (c.z i)) ∧ LinearRecurrenceNs128 (F R) c.t

def IsMatrixLinearEqPred912 : Prop := ∀ (D H : PolynomialRingsNs280) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, PolynomialRingsNs1906 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → WittSubspaceNs628 R (LinearMap.range φ.mulVecLin) → LinearRecurrenceNs128 R y → ad D.L ℝ (y - coreArithmeticDef_224 φ H.y₀) * submoduleMatrixMatrixDef_2 φ = 0 →
  ∃ (H' : PolynomialRingsNs280) (β : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.MatrixLinearNs62 H β ∧ coreArithmeticDef_224 β H'.y₀ = H.y₀ ∧ ArtinGaloisNs818 H' (F R) ∧ CoreArithmeticNs3798 (F R) φ' ∧
    φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, submoduleDef_248 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def IsMatrixExistsPred16 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → ∃ m ≤ F R, ∃ (H : Fin m → PolynomialRingsNs280) (π : ∀ j, Matrix (Fin (H j).n) (Fin D.n) ℚ),
  (∀ j, Lie.ConvexMeasureNs18 (H j).L ∧ (H j).y₀ ≠ 0 ∧ D.Hom (H j) (π j) ∧ (π j).rank = (H j).n ∧ ArtinGaloisNs818 (H j) (F R) ∧ MatrixLinearNs1734 (F R) (π j)) ∧
    ∀ x, (∀ j, π j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0
def IsArtinGaloisExistsPred568 : Prop := ∀ R m (H : Fin m → PolynomialRingsNs280), ContainsSpecialLinear R → m ≤ R → (∀ j, ArtinGaloisNs818 (H j) R) → ∃ (D : PolynomialRingsNs280) (ι : ∀ j, Matrix (Fin D.n) (Fin (H j).n) ℚ),
  ArtinGaloisNs818 D (F R) ∧ (∀ j, MatrixLinearNs1734 (F R) (ι j)) ∧ D.y₀ = ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ (H j).y₀ ∧
  (∀ j x, ι j * ad (H j).L ℚ x = ad D.L ℚ (ι j *ᵥ x) * ι j ∧ ∀ i, i ≠ j → ad D.L ℚ (ι j *ᵥ x) * ι i = 0) ∧
  Function.Bijective (fun x : ∀ j, IsPolynomialRingsEqPred490 (H j).n ℚ => ∑ j, ι j *ᵥ x j) ∧
  (∀ y : ∀ j, IsPolynomialRingsEqPred490 (H j).n ℝ, ∑ j, submoduleMatrixMatrixDef_2 (ι j) *ᵥ y j ∈ D.X ↔ ∀ j, y j ∈ (H j).X) ∧
  ∀ E, CombinatoricsGraphNs366 E → (∀ j, ∃ p : CoreArithmeticNs228 (H j) E, p.CoreArithmeticNs186) → ∃ p : CoreArithmeticNs228 D E, p.CoreArithmeticNs186
def IsFinrankExistsPred134 : Prop := ∀ R (s : Finset CoreArithmeticNs2402) n, ContainsSpecialLinear R → n ≤ R → (∀ E ∈ s, CombinatoricsGraphNs366 E ∧ PolynomialRingsNs90 R E) → ∃ r ≤ F R, ∃ E, r.Prime ∧ 3 < r ∧ CombinatoricsGraphNs366 E ∧ PolynomialRingsNs90 (F R) E ∧
  ConvexMeasureNs1308 r n E ∧ ∀ E' ∈ s, E' ≤ E ∧ n * Module.finrank ℚ E' ≤ Module.finrank ℚ E
def IsArtinGaloisExistsPred26 : Prop := ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → ∃ D' α z U₀, SchemesCurvesNs922 D D' α z ∧ ArtinGaloisNs1640 (F R) D' U₀ ∧ MatrixLinearNs1734 (F R) α ∧ LinearRecurrenceNs128 (F R) z ∧
  ∀ y ∈ D.X, submoduleMatrixMatrixDef_2 α *ᵥ y + z ∈ matrixLinearDef_666 U₀
def IsArtinGaloisEqPred978 : Prop := ∀ F, PolynomialRingsNs712 F → ArtinGaloisNs2522 F → IsValExistsPred30 F → IsMatrixLinearExistsPred480 F → PolynomialRingsStruct36 F → IsMatrixExistsPred210 F → IsArtinGaloisExistsPred562 F → IsMatrixLinearEqPred912 F → IsMatrixExistsPred16 F → IsArtinGaloisExistsPred568 F → IsFinrankExistsPred134 F → IsArtinGaloisExistsPred26 (IsCombinatoricsGraphLePred60 F)
def IsMatrixLinearExistsPred224 : Prop := ∀ (D : PolynomialRingsNs280) R, IsPolynomialRingsNeZeroPred D → CoreArithmeticNs3740.ContainsSpecialLinear D → ArtinGaloisNs1596 R D → ∃ y t m ϱ ψ a z e, ArtinGaloisNs1400 (D := D) (m := m) (F R) ϱ ψ a y z t e ∧
  (artin_galois_iff_lem_86 ψ * NormedSpace.exp ((Real.pi / 2) • MatrixLinearNs1342.matrixDetDef_42 ϱ z y)).PosDef ∧ ∃ q : ℚ, 0 < q ∧ PolynomialRingsNs410 (F R) q ∧ ∀ i, ∀ y ∈ D.X, coreArithmeticDef_224 (t i) y = y →
    ∀ v ∈ D.pp y, coreArithmeticDef_224 (t i) v = v → ((∑ k, v k • artin_galois_iff_lem_86 (ϱ k)) ^ 2 * artin_galois_iff_lem_86 (e i)).trace = q * (v ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ v)
def IsMatrixExistsPred58 : Prop := ∀ (D₁ : PolynomialRingsNs280) R, ArtinGaloisNs818 D₁ R → IsPolynomialRingsNeZeroPred D₁ → (¬ ∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D₁.L D₁.y₀ g m)) →
  ∃ (D : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₁.n) ℚ), ∃ X ≤ F R, ArtinGaloisNs1640 (F R) D (LinearMap.range ι.mulVecLin) ∧ ArtinGaloisNs72 (F R) D ∧ IsMatrixPrimeNormExistsPred4 D₁ D ι 1 X ∧ MatrixLinearNs1734 (F R) ι
def IsMatrixLinearEqPred238 : Prop := ∀ F, PolynomialRingsNs712 F → IsMatrixLinearExistsPred480 F → PolynomialRingsStruct36 F → IsMatrixExistsPred210 F → IsFinrankExistsPred134 F → IsMatrixLinearExistsPred224 F → IsMatrixExistsPred58 (IsCombinatoricsGraphLePred60 F)
def IsPrimeExistsPred156 : Prop := ∀ R D U₀, ArtinGaloisNs1640 R D U₀ → ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ ∀ y ∈ D.X, y ∈ matrixLinearDef_666 U₀ → CoreArithmeticNs1450.CoreArithmeticNs3798 D r₀ y

def matrixMatrixDef_282 : Prop := ∀ D c 𝔱 R, ArtinGaloisNs1806 R D c 𝔱 → (∀ U, CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U → WittSubspaceNs628 (F R) U) ∧ {U | CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U}.ncard ≤ F R ∧
  ∃ e : Module.Basis (Fin D.n) ℂ (IsPolynomialRingsEqPred490 D.n ℂ), (∀ i, LinearRecurrenceNs128 (F R) (e i)) ∧ ∀ i, (∀ h ∈ core_arithmetic_le_lem 𝔱, ∃ l : ℂ, ad D.L ℂ h *ᵥ e i = l • e i) ∧
    ∀ g : CoreArithmeticNs1920 D.n ℂ, (∀ x, g * ad D.L ℂ x = ad D.L ℂ (g *ᵥ x) * g) → (∀ h ∈ core_arithmetic_le_lem 𝔱, g *ᵥ h = h) → ∃ l : ℂ, g *ᵥ e i = l • e i
end PureShimuraBounds.MatrixLinearNs1292
