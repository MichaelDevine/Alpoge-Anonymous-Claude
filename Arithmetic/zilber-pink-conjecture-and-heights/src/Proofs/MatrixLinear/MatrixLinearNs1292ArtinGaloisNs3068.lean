import Proofs.MatrixLinear.MatrixLinearNs1292MatrixLinearIff
import Proofs.MatrixLinear.MatrixLinearNs1292CoreArithmeticNs3620
import Proofs.MatrixLinear.UConvexMeasure16

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1292
open PureShimura Matrix MvPolynomial Finset
open PureShimura.Lie (MatrixLinearNs946 CombinatoricsGraphNs366)
open PureShimura.Top (CoreArithmeticNs2402 SchemesCurvesNs922)
open PureShimura.W (coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4)
open PureShimura.CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
open PureShimura.LT.M (ArtinGaloisNs206)
def ArtinGaloisNs3068 (F G : Sc) : Prop := PolynomialRingsNs712 F ∧ ∀ R, IsCombinatoricsGraphLePred60 F R ≤ G R
def CoreArithmeticNs3436 (F G : Sc) : Prop := PolynomialRingsNs712 F ∧ ∀ R, artinGaloisDef (IsCombinatoricsGraphLePred60 F) R ≤ G R
variable (F : Sc)
def IsTendstoEventuallyPred2 : Prop := ∀ R (σ : Type) [Fintype σ] [DecidableEq σ], ContainsSpecialLinear R → Fintype.card σ ≤ R → (∀ (𝓔 : Set (MvPolynomial σ ℂ)) x, (∀ P ∈ 𝓔, PolynomialRingsNs8 R P) →
  {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable → (∀ P ∈ 𝓔, eval x P = 0) → LinearRecurrenceNs128 (F R) x) ∧
  ∀ (M : Matrix σ σ ℂ) (l : ℂ) x, CoreArithmeticNs3798 R M → x ≠ 0 → M *ᵥ x = l • x → PolynomialRingsNs410 (F R) l
def IsSubmoduleIffPred48 : Prop := ∀ R (E : CoreArithmeticNs2402), ContainsSpecialLinear R → PolynomialRingsNs90 R E → FiniteDimensional ℚ E ∧ Module.finrank ℚ E ≤ F R ∧
  (∃ K : ArtinGaloisNs206 E, K.d ≤ F R ∧ LinearRecurrenceNs128 (F R) K.a ∧ LinearRecurrenceNs128 (F R) K.b) ∧
  (∀ (K : ArtinGaloisNs206 E) (w : Fin K.d → ℝ), (∀ t, ∀ x ∈ E, (K.s t x).im = 0) → (∀ t, w t ≠ 0) → ∃ x ∈ E, PolynomialRingsNs410 (F R) x ∧ ∀ t, 0 < w t * (K.s t x).re) ∧
  (CombinatoricsGraphNs366 E → (∀ E' : CoreArithmeticNs2402, (∀ x, x ∈ E' ↔ x ∈ E ∧ star x = x) → PolynomialRingsNs90 (F R) E') ∧
    (∃ α ∈ E, PolynomialRingsNs410 (F R) α ∧ star α = -α ∧ ∀ σ τ : LinearRecurrenceNs94, σ α = τ α → ∀ x ∈ E, σ x = τ x) ∧
    ∃ θ ∈ E, PolynomialRingsNs410 (F R) θ ∧ IsIntegral ℤ θ ∧ star θ = θ ∧ (∀ σ ρ : LinearRecurrenceNs94, σ θ = ρ θ → LT.A.CoreArithmeticNs226 E σ ρ) ∧
      ∃ T : Finset LinearRecurrenceNs94, #T ≤ F R ∧ (∀ ρ : LinearRecurrenceNs94, ∃ σ ∈ T, σ θ = ρ θ) ∧ ∀ σ ∈ T, ∀ ρ ∈ T, σ θ = ρ θ → σ = ρ)
def IsMatrixLinearEqPred1698 : Prop := ∀ (D : PolynomialRingsNs280) 𝔱 y, D.ConvexMeasureNs1540 𝔱 y → D.cen 𝔱 = 𝔱 →
  let W := fun (l : IsPolynomialRingsEqPred490 D.n ℚ → ℂ) (x : IsPolynomialRingsEqPred490 D.n ℂ) => ∀ a ∈ 𝔱, ad D.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 a)) *ᵥ x = l a • x
  (∀ x, W 0 x ↔ x ∈ core_arithmetic_le_lem 𝔱) ∧ ⊤ ≤ Submodule.span ℂ {x | ∃ l, W l x} ∧ ∀ l x, W l x → x ≠ 0 → (∀ a ∈ 𝔱, star (l a) = -l a) ∧
    (x ∉ core_arithmetic_le_lem 𝔱 → ∀ x', W l x' → ∃ c : ℂ, x' = c • x)
def IsMatrixLinearLePred44 : Prop := ∀ (D : PolynomialRingsNs280) R (U : MatrixLinearNs1520 D.n), PolynomialRingsNs1906 R D.L → WittSubspaceNs628 R U → U ≤ D.cen U → ∀ x ∈ core_arithmetic_le_lem U, ad D.L ℂ x ^ 3 = -ad D.L ℂ x → LinearRecurrenceNs128 (F R) x
def IsMatrixExistsPred244 : Prop := ∀ n m (L : MatrixMatrixSumStruct n) (L' : MatrixMatrixSumStruct m) (α : Matrix (Fin m) (Fin n) ℚ) J J' E r (A : MatrixLinearNs942 r) U (P : MatrixLinearNs946 L J E A U),
  (∀ x, α * ad L ℚ x = ad L' ℚ (α *ᵥ x) * α) → submoduleMatrixMatrixDef_2 α * ad L ℝ J = ad L' ℝ J' * submoduleMatrixMatrixDef_2 α → (∀ i, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ P.e i ≠ 0) → ∀ U', U.map α.mulVecLin = U' →
  ∃ P' : MatrixLinearNs946 L' J' E A U', P'.μ = P.μ ∧ (P.Full → P'.Full) ∧ ∀ i, P'.e i = polynomial_rings_eq_of_matrix_lem_166 α *ᵥ P.e i ∧ P'.f i = polynomial_rings_eq_of_matrix_lem_166 α *ᵥ P.f i
def IsMatrixExistsPred66 : Prop := ∀ (D H : PolynomialRingsNs280) R (φ : Matrix (Fin D.n) (Fin H.n) ℚ) y, PolynomialRingsNs1906 R D.L → φ.rank = H.n →
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) → WittSubspaceNs628 R (LinearMap.range φ.mulVecLin) → LinearRecurrenceNs128 R y → ad D.L ℝ (y - coreArithmeticDef_224 φ H.y₀) * submoduleMatrixMatrixDef_2 φ = 0 →
  ∃ (H' : PolynomialRingsNs280) (β : _) (β' : _) (φ' : Matrix (Fin D.n) (Fin H'.n) ℤ), H'.MatrixLinearNs62 H β ∧ H.MatrixLinearNs62 H' β' ∧ β * β' = 1 ∧ β' * β = 1 ∧ coreArithmeticDef_224 β H'.y₀ = H.y₀ ∧
    ArtinGaloisNs818 H' (F R) ∧ CoreArithmeticNs3798 (F R) φ' ∧ φ'.map (Int.cast : ℤ → ℚ) = φ * β ∧ ∀ x, submoduleDef_248 x ∈ LinearMap.range φ.mulVecLin ↔ ∃ z, x = φ' *ᵥ z
def IsMatrixLinearExistsPred164 : Prop := ∀ R m (H : Fin m → PolynomialRingsNs280), ContainsSpecialLinear R → m ≤ R → (∀ j, ArtinGaloisNs818 (H j) R) → ∃ D ι π, Top.U.CoreArithmeticNs3580 D H ι π ∧ ArtinGaloisNs818 D (F R) ∧
  ∀ j, MatrixLinearNs1734 (F R) (ι j) ∧ MatrixLinearNs1734 (F R) (π j)
def IsMatrixExistsPred102 : Prop := IsMatrixLinearEqPred658 fun D E _ A P R => D.y₀ ≠ 0 → Lie.Ab A (Set.range P.μ) → ∃ D' α, SchemesCurvesNs922 D D' α 0 ∧ MatrixLinearNs1734 (F R) α ∧ ArtinGaloisNs818 D' (F R) ∧
  ∃ r', 2 ≤ r' ∧ ∃ P' : MatrixLinearNs946 D'.L D'.y₀ E (CartanMatrix.A r') ⊤, P'.Full ∧ (∃ σ, P'.μ σ ≠ 0) ∧ IsMultiplicativeSpectrumPoint (F R) P'
def IsNcardAbsLePred14 : Prop := matrixMatrixDef_282 F ∧ ∀ D c 𝔱 R, ArtinGaloisNs1806 R D c 𝔱 → {U | CoreArithmeticNs3762.IsFinrankEqZeroPred c 𝔱 U}.encard ≤ F R
open PureShimura.MatrixLinearNs1342 hiding CoreArithmeticNs3798 ArtinGaloisNs842 in
def IsMatrixLinearExistsPred360 : Prop := IsPolynomialRingsPropPred60 fun {r} A 𝓜 ϖ s E h ν 𝔪 => ∀ R I I' β π, ContainsSpecialLinear R → r ≤ R → #s ≤ R → LinearRecurrenceNs128 R h → CoreArithmeticNs3552 A 𝓜 I I' β → ∃ K K', CoreArithmeticNs3798 (F R) K ∧
  CoreArithmeticNs3798 (F R) K' ∧ (∀ I₁, I ⊆ I₁ → IsPolynomialRingsEqZeroPred E h ν (𝔪 I₁) K K') ∧ (∀ C, CoreArithmeticNs782 (𝔪 I) C → C * K = K * C) ∧ zmodDef_386 ν (𝔪 I) (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K K' ∧
  ∀ col, IsPolynomialRingsExistsPred124 A 𝓜 ϖ s col I' β π → MatrixLinearNs1342.ArtinGaloisNs842 (fun i => CoreArithmeticNs3786 s (I' i) (π i)) K'
def IsMatrixLinearExistsPred162 (R : ℕ) (D : PolynomialRingsNs280) : Prop := ∃ g ≤ R, ∃ m ≤ R, ∃ c : MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m, (∀ i, MatrixLinearNs1734 R (c.ρ i)) ∧ (∀ i, MatrixLinearNs1734 R (c.z i)) ∧ LinearRecurrenceNs128 R c.t
def IsMatrixLinearExistsPred12 : Prop := IsMatrixExistsPred58 F ∧ ∀ (D : PolynomialRingsNs280) R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → (∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) → IsMatrixLinearExistsPred162 (F R) D
end PureShimuraBounds.MatrixLinearNs1292
