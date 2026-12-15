import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30
import Proofs.CoreArithmetic.MatrixLinearNs1772MatrixLinearNs1980
import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open Matrix MvPolynomial Classical
open PolynomialRingsNs1684 (CoreArithmeticNs28 matrixMatrixDef_106 CoreArithmeticNs3878 Eqv)
open W (coreArithmeticDef_224 IsMatrixPrimeNormExistsPred4 IsPolynomialRingsNeZeroPred CoreArithmeticNs40 PolynomialRingsNs988 ComplexAnalyticNs64 ComplexAnalyticNs18 deriv_dvd_lem matrix_eq_lem_36 deriv_eq_zero_lem CoreArithmeticNs86 CombinatoricsGraphNs12)
open PolynomialRingsNs606 (MatrixLinearNs898 IsLinearRecurrenceMemPred2 ConvexMeasureCellNs8 CoreArithmeticNs2236 IsSumExistsPred4)

section
variable (D : PolynomialRingsNs280) (M w : ℕ)
abbrev mvpolyPolyDef_1138 := Fin (deriv_eq_zero_lem D + 1)
def ArtinGaloisNs2734 (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (𝔇 : MvPolynomial (mvpolyPolyDef_1138 D) ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop := ComplexAnalyticNs18 D β ∧
  (∃ m, D.ArtinGaloisNs1316 M m h ∧ m + (w * (deriv_eq_zero_lem D + 1) + 1) = w * 𝔇.totalDegree) ∧ ∀ y ∈ D.X, eval (s y) 𝔇 = h y * deriv_dvd_lem D β s y
def hat (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : D.X × ℂ → ℂ := fun p => p.2 ^ k * f p.1
def PolynomialRingsNs1660 : Subalgebra ℂ (D.X × ℂ → ℂ) := Algebra.adjoin ℂ {g | ∃ k f, D.ArtinGaloisNs1316 M (w * k) f ∧ g = hat D k f}
variable {D}
def complexAnalyticDef_90 (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) : Submodule ℂ (PolynomialRingsNs1660 D M w) := .span ℂ {r | ∃ f, IsLinearRecurrenceMemPred2 D Γ (w * k) f ∧ r.1 = hat D k f}
variable {M w}
def matrixLinearDef_252 (y : D.X) (t : ℂ) : PolynomialRingsNs1660 D M w →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (y, t)).comp (PolynomialRingsNs1660 D M w).val
def polynomial_rings_eq_lem_74 (r : PolynomialRingsNs1660 D M w) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ := if h : y ∈ D.X then r.1 (⟨y, h⟩, 1) else 0
def CoreArithmeticNs1678 (y : D.X) (j : ℕ) : Ideal (PolynomialRingsNs1660 D M w) := .span {r | CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) y j}
def matrix_linear_le_of_matrix_lem_2 (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (i : mvpolyPolyDef_1138 D) (k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ℂ :=
  ((Matrix.of fun j => (Fin.cons (s y j) fun a => matrix_eq_lem_36 D (β a) (s · j) y : mvpolyPolyDef_1138 D → ℂ)).updateRow i
    (Fin.cons (k * f y) fun a => matrix_eq_lem_36 D (β a) f y)).det
end
variable (S : WittSubspaceNs1120)
structure CoreArithmeticNs812 (D : PolynomialRingsNs280) (Γ : Subgroup (matrixLinearDef_768 D.n)) (M w : ℕ) (Ξ : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (Y : ℝ) (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ)
    (𝔇 : MvPolynomial (mvpolyPolyDef_1138 D) ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  emb : ∃ (r Δ : ℕ) (z : _ → Fin r → ℂ), Δ ≤ Y ∧ CoreArithmeticNs40 D 3 w z Δ ∧ PolynomialRingsNs988 D 3 w ((S.C D).θ 3) z ∧ ComplexAnalyticNs64 D z Ξ Y s 𝔇
  polynomial_rings_eq_lem_2490 : ArtinGaloisNs2734 D 3 w s 𝔇 β h
  core_arithmetic_eq_of_matrix_lem_476 : ConvexMeasureCellNs8 D Γ M ∧ Real.log M ≤ Y ∧ 2 ≤ Y ∧ ↑Ξ ⊆ D.X ∧ ∃ b ∈ Ξ, CoreArithmeticNs86 Y (s b)
def abelianHeightsDef_396 {D : PolynomialRingsNs280} {M w : ℕ} (s : IsPolynomialRingsEqPred490 D.n ℝ → mvpolyPolyDef_1138 D → ℂ) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (x : mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w)
    (δ : mvpolyPolyDef_1138 D → Derivation ℂ (PolynomialRingsNs1660 D M w) (PolynomialRingsNs1660 D M w)) : Prop := ∀ i, (x i).1 = hat D 1 (s · i) ∧
  ∀ k, ∀ r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k, ∀ y ∈ D.X, polynomial_rings_eq_lem_74 (δ i r) y = h y * matrix_linear_le_of_matrix_lem_2 β s i k (polynomial_rings_eq_lem_74 r) y
def IsArtinGaloisIffPred72 (P : ℕ → ∀ (D : PolynomialRingsNs280) (_ : Subgroup (matrixLinearDef_768 D.n)) (M w : ℕ), ℝ → MvPolynomial (mvpolyPolyDef_1138 D) ℂ → (mvpolyPolyDef_1138 D → PolynomialRingsNs1660 D M w) →
    (mvpolyPolyDef_1138 D → Derivation ℂ (PolynomialRingsNs1660 D M w) (PolynomialRingsNs1660 D M w)) → Prop) : Prop := ∀ n, ∃ c, ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h x δ, D.n ≤ n →
  CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h → abelianHeightsDef_396 s β h x δ → PolynomialRingsNs748 (complexAnalyticDef_90 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) → P c D Γ M w Y 𝔇 x δ

def IsSumIffPred12 : Prop := ∀ (D : PolynomialRingsNs280) M w, IsDomain (PolynomialRingsNs1660 D M w) ∧ (∀ r : PolynomialRingsNs1660 D M w, polynomial_rings_eq_lem_74 r ∈ D.IsNormAbsExistsPred8) ∧ ⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k = ⊤ ∧
  (∀ (s : Finset ℕ) (v : ℕ → PolynomialRingsNs1660 D M w), (∀ k, v k ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k) → ∑ k ∈ s, v k = 0 → ∀ k ∈ s, v k = 0) ∧
  ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k r, r ∈ complexAnalyticDef_90 M w Γ k ↔ IsLinearRecurrenceMemPred2 D Γ (w * k) (polynomial_rings_eq_lem_74 r) ∧ r.1 = hat D k (polynomial_rings_eq_lem_74 r)
def IsPolynomialRingsLtPred112 : Prop := ∀ (D : PolynomialRingsNs280) β, ComplexAnalyticNs18 D β → (∀ a f g (c : ℂ), D.ComplexAnalyticNs154 f → D.ComplexAnalyticNs154 g → D.ComplexAnalyticNs154 (matrix_eq_lem_36 D (β a) f) ∧ ∀ y ∈ D.X,
    matrix_eq_lem_36 D (β a) (f * g) y = f y * matrix_eq_lem_36 D (β a) g y + g y * matrix_eq_lem_36 D (β a) f y ∧ ∀ u, Set.EqOn u (c • f + g) D.X →
      matrix_eq_lem_36 D (β a) u y = c * matrix_eq_lem_36 D (β a) f y + matrix_eq_lem_36 D (β a) g y) ∧ ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ w k s f i, (∀ j, IsLinearRecurrenceMemPred2 D Γ w (s · j)) →
    IsLinearRecurrenceMemPred2 D Γ (w * k) f → IsLinearRecurrenceMemPred2 D Γ (w * (k + deriv_eq_zero_lem D) + 1) (matrix_linear_le_of_matrix_lem_2 β s i k f)
def IsCardEqPred4 : Prop := ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h, CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h →
  ∃ x δ, abelianHeightsDef_396 s β h x δ ∧ PolynomialRingsNs748 (complexAnalyticDef_90 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1)
def IsMatrixLinearIffPred16 : Prop := ∀ D : PolynomialRingsNs280, (∀ β f, ComplexAnalyticNs18 D β → D.ComplexAnalyticNs154 f → ∀ y ∈ D.X, CoreArithmeticNs28 D f y 0 ∧ ∀ j,
    CoreArithmeticNs28 D f y (j + 1) ↔ f y = 0 ∧ ∀ a, CoreArithmeticNs28 D (matrix_eq_lem_36 D (β a) f) y j) ∧ (∀ f, D.ComplexAnalyticNs154 f → ∀ y ∈ D.X, (∀ j, CoreArithmeticNs28 D f y j) → ∀ x ∈ D.X, f x = 0) ∧
  ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k f, IsLinearRecurrenceMemPred2 D Γ k f → ∀ γ ∈ Γ, ∀ y ∈ D.X, ∀ j, CoreArithmeticNs28 D f (arithmeticAction γ y) j ↔ CoreArithmeticNs28 D f y j
def IsMatrixLinearIffPred144 : Prop := IsArtinGaloisIffPred72 S fun _ D Γ M w _ 𝔇 x δ => ArtinGaloisNs2104 (complexAnalyticDef_90 M w Γ) x δ 𝔇 matrixLinearDef_252 CoreArithmeticNs1678 ∧ ∀ (r : PolynomialRingsNs1660 D M w) y j, r ∈ CoreArithmeticNs1678 y j ↔ CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) y j
def IsHasDerivEventuallyPred4 : Prop := IsArtinGaloisIffPred72 S fun _ D Γ M w _ 𝔇 x δ => ∀ U y₀, D.ArtinGaloisNs1668 U y₀ → (∃ y ∈ D.submoduleAbsDef U y₀, polynomial_rings_eq_lem_74 (aeval x 𝔇) y ≠ 0) →
  ∃ J : Finset (mvpolyPolyDef_1138 D), J.card + D.finrankDef_12 U y₀ ≤ deriv_eq_zero_lem D ∧ ∀ k, ∀ g ∈ complexAnalyticDef_90 M w Γ k, (∀ y ∈ D.submoduleAbsDef U y₀, polynomial_rings_eq_lem_74 g y = 0 ∧ ∀ i ∈ J, polynomial_rings_eq_lem_74 (δ i g) y = 0) →
    ∀ i, ∀ y ∈ D.submoduleAbsDef U y₀, polynomial_rings_eq_lem_74 (δ i g) y = 0
def IsAbsEventuallyPred4 : Prop := IsArtinGaloisIffPred72 S fun c D Γ M w Y _ x _ => ∃ Δ : ℕ, Δ ≤ Y ^ c ∧ ArtinGaloisNs1262 (complexAnalyticDef_90 M w Γ) x Δ (Δ * M ^ D.n ^ 2)
def IsSubmoduleAbsProdEventuallyPred : Prop := IsArtinGaloisIffPred72 S fun _ _ Γ M w _ _ x _ => ∃ q, 0 < q ∧ ∀ k, q ∣ k →
  complexAnalyticDef_90 M w Γ k ≤ Submodule.span ℂ {r ∈ complexAnalyticDef_90 M w Γ k | MatrixLinearNs2282 x PolynomialRingsNs2 r}
def IsPolynomialRingsEqPred76 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h → ∀ h_step_hyp_61210 ⊆ Ξ, ∀ d : ℕ, IsSumExistsPred4 D Γ h_step_hyp_61210 d →
  ∀ k j : ℕ, ∃ (ρ : ℕ) (Λ : PolynomialRingsNs1660 D M w →ₗ[ℂ] Fin ρ → ℂ), (ρ : ℝ) ≤ d * (k + j + 1) ^ deriv_eq_zero_lem D * Y ^ c ∧
    ∀ r ∈ complexAnalyticDef_90 M w Γ k, Λ r = 0 → ∀ b ∈ h_step_hyp_61210, CoreArithmeticNs28 D (polynomial_rings_eq_lem_74 r) b j

def IsMvpolyPolyLogHeightExistsPred6 : Prop := ∀ n, ∃ c : ℕ, ∀ (D : PolynomialRingsNs280) Γ M w Ξ Y s 𝔇 β h, D.n ≤ n → CoreArithmeticNs812 S D Γ M w Ξ Y s 𝔇 β h → ∀ h_step_hyp_61210 ⊆ Ξ,
  ∀ (h_step_hyp_51016 : Finset (IsPolynomialRingsEqPred490 D.n ℝ)) (d Z R m k₀ : ℕ), (∀ b ∈ h_step_hyp_61210, CoreArithmeticNs86 Y (s b)) → IsSumExistsPred4 D Γ h_step_hyp_61210 d → d * (Y + Z + m) ^ c < R → ∃ k : ℕ, k₀ < k ∧ ∃ F,
    IsLinearRecurrenceMemPred2 D Γ (w * k) F ∧ (∀ b ∈ h_step_hyp_61210, CoreArithmeticNs28 D F b (m * k)) ∧
    (∀ h_step_hyp_16826 : Finset _, ↑h_step_hyp_16826 ⊆ abelian_heights_le_lem_94 Γ h_step_hyp_51016 → R ≤ h_step_hyp_16826.card → CoreArithmeticNs2236 D Γ Z h_step_hyp_16826 → ∃ b ∈ h_step_hyp_16826, ¬ CoreArithmeticNs28 D F b (w * k)) ∧
    (∀ j : ℕ, ∀ T ⊆ Ξ, (∀ b ∈ T, ¬ CoreArithmeticNs28 D F b j) → ∃ (k' : ℕ) (G : _), k' ≤ (k + j) * Y ∧ IsLinearRecurrenceMemPred2 D Γ (w * k') G ∧
      CombinatoricsGraphNs12 D.X ((k + j) * Y ^ c) k' G s ∧ (∀ b ∈ T, G b ≠ 0) ∧ ∀ y ∈ D.X, ∀ i, CoreArithmeticNs28 D F y (i + j) → CoreArithmeticNs28 D G y i) ∧
    ((∃ y ∈ D.X, F y ≠ 0) → ∃ (j : ℕ) (G : _), j ≤ (Y * M) ^ c ∧ D.ArtinGaloisNs1316 3 j G ∧ (∃ y ∈ D.X, G y ≠ 0) ∧
      ∀ b ∈ Ξ, CoreArithmeticNs28 D F b k → G b = 0)
def IsMatrixLinearEqPred1244 : Prop := IsSubmoduleIffPred48 → IsArtinGaloisExistsPred206 → IsLogCoeffExistsPred → IsLinearRecurrenceIffPred8 → IsSumExistsPred40 → IsMvpolyPolyExistsPred222 → IsSumIffPred12 → IsCardEqPred4 S → IsMatrixLinearIffPred16 → IsMatrixLinearIffPred144 S → IsAbsEventuallyPred4 S → IsSubmoduleAbsProdEventuallyPred S → IsPolynomialRingsEqPred76 S → MatrixLinearNs1772.IsCardSumExistsPred8 → IsMvpolyPolyLogHeightExistsPred6 S
def IsPrimeCoprimeExistsPred4 : Prop := ∀ (D₀ D : PolynomialRingsNs280) n X Γ M (A : Finset (MatrixLinearNs898 D₀ D)), IsPolynomialRingsNeZeroPred D₀ → PolynomialRingsNs606.IsSubmoduleLogCardExistsPred Γ M A n X → ∀ α ∈ A,
  (∀ γ₀ ∈ D₀.core_arithmetic_eq_of_matrix_lem_476 (M ^ 3), ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, α * matrixMatrixDef_106 γ₀.1 = matrixMatrixDef_106 γ.1 * α) ∧
    ∀ p E, p.Prime → M.Coprime p → ∀ g₀ ∈ MatrixLinearNs1772.ConvexMeasureGenNs D₀ p E (M ^ 3), ∃ g ∈ MatrixLinearNs1772.ConvexMeasureGenNs D p E M, α * g₀ = g * α
def CoreArithmeticNs1250 : Prop := ∀ D₀, CoreArithmeticNs3740.ArtinGaloisNs72 D₀ → MatrixLinearNs1772.WittSubspaceNs1056 (S.C D₀) → ∀ n, ∃ c : ℕ, ∀ D ι (X : ℕ), IsPolynomialRingsNeZeroPred D → D.n ≤ n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
  ∃ (r w : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), CoreArithmeticNs40 D 3 w z ((X + 2) ^ c) ∧ PolynomialRingsNs988 D 3 w ((S.C D).θ 3) z ∧
    (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇 β h, ComplexAnalyticNs64 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ ArtinGaloisNs2734 D 3 w s 𝔇 β h) ∧
    ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, IsMatrixPrimeNormExistsPred4 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
      MatrixLinearNs1772.PolynomialRingsNs1260 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c)
def IsMatrixLinearEqPred1458 : Prop := CoreArithmeticNs1250 S → IsMvpolyPolyLogHeightExistsPred6 S → IsPrimeCoprimeExistsPred4 → IsMatrixLinearIffPred16 → MatrixLinearNs1772.IsMatrixLePred6 → MatrixLinearNs1772.IsFinrankExistsPred72 S → MatrixLinearNs1772.IsFinrankPrimeValExistsPred → CoreArithmeticNs3740.MatrixLinearStruct282 → PolynomialRingsNs606.IsCoprimeAbsExistsPred6 S
def IsMatrixLinearEqPred1052 : Prop := CoreArithmeticNs1250 S → IsMvpolyPolyLogHeightExistsPred6 S → IsPrimeCoprimeExistsPred4 → IsMatrixLinearIffPred16 → MatrixLinearNs1772.IsMatrixLePred6 → MatrixLinearNs1772.IsFinrankExistsPred72 S → MatrixLinearNs1772.IsFinrankPrimeValExistsPred → CoreArithmeticNs3740.MatrixLinearStruct282 → PolynomialRingsNs606.IsPolynomialRingsExistsPred204 → PolynomialRingsNs606.IsFinrankCoprimeExistsPred2 S

end PureShimura.CombinatoricsGraphNs948
