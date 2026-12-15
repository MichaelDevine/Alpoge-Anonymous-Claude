import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticNs2324
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticIff
import Proofs.MatrixLinear.EAlgClosureLoc10

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix
open Lie (MatrixLinearNs34)

def IsCoprimeEqPred : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), MatrixLinearNs1720 p R →
  (∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧
    ∀ i, f (MvPolynomial.X i) = Ideal.Quotient.mk _ (t i)) → ∀ (B : Type) [CommRing B] (I : Ideal B), IsAdicComplete I B →
  (p : B) ∈ I → ∀ (x : R →+* B ⧸ I) (τ : Fin m → B), (∀ i, Ideal.Quotient.mk I (τ i) = x (t i)) →
    ∃! x' : R →+* B, (Ideal.Quotient.mk I).comp x' = x ∧ ∀ i, x' (t i) = τ i
def CoreArithmeticNs3962 : Prop := ∀ n l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 n l), MatrixLinearNs1452.Std H → ∃ N : ℕ, 0 < N ∧ (∀ g : CoreArithmeticNs1920 n ℂ, MatrixLinearNs34 H.L g → g ^ N ∈ MatrixLinearNs1452.G H ⊤ ⊤ ∧
  ∀ k ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), g * k * g⁻¹ ∈ MatrixLinearNs1452.G H ⊤ ⊤) ∧
  ∃ cl : CoreArithmeticNs1920 n ℂ → Fin N, ∀ g g', MatrixLinearNs34 H.L g → MatrixLinearNs34 H.L g' → cl g = cl g' → g * g'⁻¹ ∈ MatrixLinearNs1452.G H ⊤ ⊤
def IsPrimeDvdPred16 : Prop := ∀ n (L : MatrixMatrixSumStruct n) (α : CoreArithmeticNs1920 n ℚ) (N : ℕ), (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 → MatrixLinearNs34 L α → 0 < N →
  (∀ i j, ((α - 1) i j / 3).den.Coprime 3) → ∃ s u : CoreArithmeticNs1920 n ℂ, MatrixLinearNs34 L s ∧ MatrixLinearNs34 L u ∧ CoreArithmeticNs3762.coeff_deg_sum_mem_lem α = s ^ N * u ^ N ∧
    ∀ W : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ), (∀ x, ∀ y ∈ W, ad L ℂ x *ᵥ y ∈ W) → (∀ y ∈ W, CoreArithmeticNs3762.coeff_deg_sum_mem_lem α *ᵥ y ∈ W) → ∀ y ∈ W, s *ᵥ y ∈ W ∧ u *ᵥ y ∈ W
def AbelianHeightsStruct196 : Prop := ∀ n (L : MatrixMatrixSumStruct n), (matrix_linear_mem_lem_2370 L ℚ).det ≠ 0 → ∃ c : ℕ, 0 < c ∧ ∀ (K : Type) [Field K] [CharZero K] (h : IsPolynomialRingsEqPred490 n K) (z : K),
  z ≠ 0 → (∃ s : Finset ℤ, Polynomial.aeval (ad L K h) (∏ i ∈ s, (Polynomial.X - Polynomial.C i : Polynomial ℤ)) = 0) →
  ∃ τ ∈ Submonoid.closure {u | ∃ x, IsNilpotent (ad L K x) ∧ u = IsNilpotent.exp (ad L K x)},
    ∀ (x : IsPolynomialRingsEqPred490 n K) (i : ℤ), ad L K h *ᵥ x = (i : K) • x → τ *ᵥ x = z ^ (c * i) • x
def IsCardExistsPred118 : Prop := IsCoreArithmeticPropPred68 fun p _ _ _ H μ Λ R _ a A _ => ∀ m' (R' : Type) [CommRing R'] (a' : CoreArithmeticNs812 _ m' R') (η : R' →+* R) Γ,
  a'.ConvexMeasureSitesNs2 p H μ Λ → IsArtinGaloisNeZeroPred6 H Λ Γ → CoreArithmeticNs3732 H μ Γ → (∀ i, IsSumEqPred30 H a a' (a.d i) (RingHom.id R) η Γ) → ∀ I (π : A) (x : R →+* A) y,
    MatrixLinearNs1610 p I π → TensorLiouvilleNs16 (Ideal.span {π}) (x.comp η) y → ∃ x', TensorLiouvilleNs16 (Ideal.span {π}) x x' ∧ x'.comp η = y
def IsArtinGaloisExistsPred554 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱, Top.IsMvpolyPolyMvpolyExistsPred18 D → CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱 → E.ArtinGaloisNs452 D ∧ ∃ (l : ℕ) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 D.n l) (P : CoreArithmeticNs1920 D.n ℂ), MatrixLinearNs1452.Std H ∧
  IsUnit P ∧ (∀ i j, IsAlgebraic ℚ (P i j)) ∧ (∀ x, P * ad H.L ℂ x = ad D.L ℂ (P *ᵥ x) * P) ∧
    ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H x → P *ᵥ x ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ)))
def IsSubmoduleExistsPred36 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱, Top.IsMvpolyPolyMvpolyExistsPred18 D → CoreArithmeticNs3762.ContainsSpecialLinear D D.y₀ 𝔱 → ∃ (c : ℕ) (ζ : ℂ), IsAlgebraic ℚ ζ ∧ ∀ p (e : Loc p), c < p →
  e.v.σ ζ = ζ → (∀ h ∈ Submodule.span ℂ (mvpoly_poly_eq_lem_10 '' (matrixLinearDef_666 𝔱 : Set (IsPolynomialRingsEqPred490 D.n ℝ))), (∀ (x : IsPolynomialRingsEqPred490 D.n ℂ) (l : ℂ), x ≠ 0 →
    ad D.L ℂ h *ᵥ x = l • x → ∃ k : ℤ, l = k) → ∃ δ', CoreArithmeticNs3762.WittSubspaceNs24 e.w 𝔱 3 h δ') → IsCoprimeExistsPred10 D p
def IsLinearRecurrenceEqPred142 : Prop := MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixLinearNs1452.IsArtinGaloisExistsPred448 → CoreArithmeticNs3962
def IsSchemesCurvesEqPred260 : Prop := MatrixLinearNs1452.IsAbsLePred72 → IsPrimeDvdPred16
def IsSchemesCurvesEqPred208 : Prop := MatrixLinearNs1452.IsAbsLePred72 → AbelianHeightsStruct196
def IsSchemesCurvesEqPred104 : Prop := MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixLinearNs1452.IsFinrankExistsPred134 → IsPolynomialRingsEqPred130 → IsMatrixExistsPred180 → CoreArithmeticNs1694 → IsCardExistsPred118
def IsSchemesCurvesEqPred38 : Prop := MatrixLinearNs1452.MvpolyPolyStruct108 → MatrixLinearNs1452.IsArtinGaloisExistsPred448 → MatrixLinearNs1452.IsMatrixLinearExistsPred484 → E.IsMatrixLinearExistsPred252 → MatrixLinearNs806.IsMatrixExistsPred68 → IsNcardAbsExistsPred22 → IsArtinGaloisExistsPred554 → IsSubmoduleExistsPred36
end PureShimura.CoreArithmeticNs1734
