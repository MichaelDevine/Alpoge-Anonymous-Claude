import Proofs.PolynomialRings.PureShimuraBoundsArtinGaloisNs818
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.MatrixLinear.MatrixLinearNs1586MatrixLinearIff
import Proofs.PolynomialRings.PolynomialRingsNs1568MvpolyPolyIdeal
import Proofs.ComplexAnalytic.MatrixLinearNs826AnalyticTendstoNorm

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Filter Topology
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open W (IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 deriv_eq_zero_lem coreArithmeticDef_224 artin_galois_iff_lem_86)
open CoreArithmeticNs3740 (CoreArithmeticStepNs2 ConvexMeasureCellNs8 Span)
open MatrixLinearNs826 (CoreArithmeticNs3204 CoreArithmeticNs812 ComplexAnalyticNs18 PolynomialRingsNs2040 IsSubmoduleEqZeroPred6 WittSubspaceNs134 polynomialRingsDef_184)

def PolynomialRingsNs402 {κ : Type} (b : ℕ) (x : κ → ℂ) : Prop := x ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i, PolynomialRingsNs410 b (s * x i)
section
variable (F : ℕ → ℕ) (D : PolynomialRingsNs280) {κ : Type} {r : ℕ}
def CoreArithmeticNs782 (B : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) : Prop := D.CombinatoricsGraphNs366 y ∧ IsArtinGaloisEqPred1018 ℝ B y
def Val (R : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := ∀ B ≥ R, ∀ y, CoreArithmeticNs782 D B y → PolynomialRingsNs402 (F B) (u y)
def MatrixLinearNs1928 (f : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := LinearIndependent ℂ fun i (y : D.X) => f y i
def AbelianHeightsNs490 [Fintype κ] (k : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := 0 < k ∧ ∀ j f, D.ArtinGaloisNs1316 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j
structure CoreArithmeticNs842 (R : ℕ) : Prop where
  sd : ArtinGaloisNs818 D R
  dim : ∀ B ≥ R, ∀ Γ k n (f : _ → Fin n → ℂ), ConvexMeasureCellNs8 D Γ B → (∀ i, CoreArithmeticStepNs2 D Γ 1 k (f · i)) → MatrixLinearNs1928 D f → n ≤ F B * (k + 1) ^ deriv_eq_zero_lem D
  core_arithmetic_eq_lem_9302 : ∀ B ≥ R, ∀ Γ, ∀ k ≤ B, ∀ f, ConvexMeasureCellNs8 D Γ B → CoreArithmeticStepNs2 D Γ 1 k f → (∀ y, CoreArithmeticNs782 D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0
  gen : ∀ B ≥ R, ∀ M, ConvexMeasureSitesNs M B → IsAbsExistsPred132 D M (F B)
structure PolynomialRingsNs1532 (B : ℕ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (k : ℕ) (u : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop where
  sz : ConvexMeasureCellNs8 D Γ (F B) ∧ k + r ≤ F B ∧ Val F D B u
  polynomial_rings_iff_lem_218 : (∀ i, CoreArithmeticStepNs2 D Γ 1 k (u · i)) ∧ AbelianHeightsNs490 D k u
  sep : ∀ x ∈ D.X, ∀ x' ∈ D.X, ConvexMeasureNs1122 (u x) (u x') → ∃ γ ∈ Γ, x' = arithmeticAction γ x
def CoreArithmeticNs886 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, ConvexMeasureSitesNs M B → ∃ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ k r u, PolynomialRingsNs1532 (r := r) F D B Γ k u
def SchemesCurvesStruct258 (M w : ℕ) {r : ℕ} (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) : Prop := MatrixLinearNs1928 D η ∧ PureShimura.AbelianHeightsNs16.ConvexMeasureNs1494 D M η w
def ConvexMeasureNs74 (P : ∀ (_ _ : ℕ) {r : ℕ}, (IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) → Prop) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M m, ConvexMeasureSitesNs M B → 0 < m → m ≤ B →
  ∃ (w r : ℕ) (η : _ → Fin r → ℂ), m ∣ w ∧ w + r ≤ F B ∧ P M w η ∧ Val F D B η
def ArtinGaloisNs2082 (c : IsPolynomialRingsEqPred490 D.n ℝ) (α : CoreArithmeticNs1920 D.n ℚ) : Prop := PolynomialRingsNs2040 D α ∧ artin_galois_iff_lem_86 α ∈ W.CoreArithmeticNs4008 D ∧ coreArithmeticDef_224 α c = c ∧ ∃ (O : ValuationSubring ℂ) (π : ℂ), π ≠ 0 ∧
  O.valuation π < 1 ∧ LinearMap.range (D.pm c).mulVecLin ≤ ⨆ l, ⨆ _ : O.valuation l = O.valuation π,
    Module.End.eigenspace (MatrixLinearNs826.coeff_deg_sum_mem_lem D α).mulVecLin l
def ArtinGaloisNs1780 (R : ℕ) : Prop := ∃ t, ∀ B ≥ R, (∀ Γ, ∀ k ≤ B, ∀ f, ConvexMeasureCellNs8 D Γ B → CoreArithmeticStepNs2 D Γ 1 k f → (∀ l y, CoreArithmeticNs3740.SchemesCurvesNs922 D (F B) t l → coreArithmeticDef_224 l y = y →
    W.IsMultiplicativeSpectrumPoint D (F B) y → f y = 0) → ∀ y ∈ D.X, f y = 0) ∧ ∀ M, ConvexMeasureSitesNs M B → ∃ w, (∀ r (z : _ → Fin r → ℂ), MatrixLinearNs1928 D z → Span D D.X (D.ArtinGaloisNs1316 M w) z →
  W.CoreArithmeticNs40 D M w z (F B)) ∧ ∀ B' ≥ B, ∃ (r : ℕ) (z : _ → Fin r → ℂ) (w' : ℕ) (v : _), MatrixLinearNs1928 D z ∧ Span D D.X (D.ArtinGaloisNs1316 M w) z ∧ w' ≤ F B ∧
    MatrixLinearNs1676.ArtinGaloisMemNs D (D.core_arithmetic_eq_of_matrix_lem_476 M) w' v ∧ ∀ l y, CoreArithmeticNs3740.SchemesCurvesNs922 D B' t l → coreArithmeticDef_224 l y = y → W.IsMultiplicativeSpectrumPoint D B' y → v y ≠ 0 → PolynomialRingsNs402 (F B') (z y)
def IsArtinGaloisExistsPred404 (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, ConvexMeasureSitesNs M B → ∃ (w r : ℕ) (z : _ → Fin r → ℂ), W.CoreArithmeticNs40 D M w z (F B) ∧ Val F D B z
def CoreArithmeticNs1462 (K : ℂ → Prop) (j : ℕ) (η : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (f : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop := ∃ (t : ℂ) (P : κ → MvPolynomial (Fin r) ℂ),
  t ≠ 0 ∧ ∀ i, (P i).IsHomogeneous j ∧ (∀ m, K ((P i).coeff m)) ∧ ∀ y ∈ D.X, f y i = t * eval (η y) (P i)
def prodDef_104 (a : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (I : Fin a → κ) : ℂ := ∏ l, θ y (I l)
end
variable (F : ℕ → ℕ)

def IsArtinGaloisExistsPred320 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → (∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) ∨
  ∃ D' ι, ArtinGaloisNs818 D' (F R) ∧ IsPolynomialRingsNeZeroPred D' ∧ MatrixLinearNs1734 (F R) ι ∧ IsMatrixPrimeNormExistsPred4 D D' ι (F R) (F R) ∧ ArtinGaloisNs1780 F D' (F R)
def IsArtinGaloisExistsPred52 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → (∃ g m, Nonempty (MatrixLinearNs642.CombinatoricsGraphNs30 D.L D.y₀ g m)) → CoreArithmeticNs886 F D R
def IsArtinGaloisEqPred2226 : Prop := ∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → CoreArithmeticNs842 F D R
def CoreArithmeticNs1074 : Prop := ∀ D R y, ArtinGaloisNs818 D R → W.IsMultiplicativeSpectrumPoint D R y → (∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, CoreArithmeticNs782 D (F R) (arithmeticAction γ y)) ∧
  ∀ α, D.MatrixLinearNs62 D α → MatrixLinearNs1734 R α → MatrixLinearNs1734 R α⁻¹ → W.IsMultiplicativeSpectrumPoint D (F R) (coreArithmeticDef_224 α y)
def CoreArithmeticNs3728 : Prop := ∀ D R, ArtinGaloisNs818 D R → ∃ (m : ℕ) (E : Fin m → PolynomialRingsNs280) (π : ∀ j, Matrix (Fin (E j).n) (Fin D.n) ℚ)
  (ι : ∀ j, Matrix (Fin D.n) (Fin (E j).n) ℚ), (∀ j, ArtinGaloisNs818 (E j) (F R) ∧ IsPolynomialRingsNeZeroPred (E j) ∧ MatrixLinearNs1734 (F R) (π j) ∧ MatrixLinearNs1734 (F R) (ι j) ∧ D.Hom (E j) (π j) ∧
    π j * ι j = 1 ∧ ∀ i, i ≠ j → π i * ι j = 0) ∧ ∀ y ∈ D.X, ∑ j, coreArithmeticDef_224 (ι j * π j) y = y

def IsMvpolyPolyLinIndepExistsPred : Prop := ∀ (e Δ : ℕ) (Y κ : Type) [Fintype κ] (X : Set Y) (z : Y → κ → ℂ), let V := fun P => ∀ y ∈ X, eval (z y) P = 0
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → V (P * P') → V P ∨ V P') →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) → LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) →
    n ≤ Δ * (j + 1) ^ e) → (∃ L : Matrix (Fin (e + 1)) κ ℂ, W.CoreArithmeticNs146 X fun y => L *ᵥ z y) → ∀ x,
  (∀ j ≤ Δ * (e + 1) ^ e, ∀ P, P.IsHomogeneous j → V P → eval x P = 0) → ∀ j P, P.IsHomogeneous j → V P → eval x P = 0
def CardStruct2 : Prop := ∀ (σ : Type) [Fintype σ] R (S : (σ → ℂ) → Prop) x, ContainsSpecialLinear R → Fintype.card σ ≤ R → IsArtinGaloisEqPred1512 R S → S x →
  (∀ᶠ x' in 𝓝[≠] x, ¬ S x') → IsArtinGaloisEqPred1018 ℂ (A 15 R) x
def SumStruct4 : Prop := ∀ (n : ℕ) (l : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (O : ValuationSubring ℂ) (π a : ℂ), π ≠ 0 → O.valuation π < 1 →
  (∀ i, O.valuation (l i) = O.valuation π) → AnalyticAt ℂ f 0 → (∀ᶠ v in 𝓝 0, f (l * v) = a * f v) →
  (a = 1 → ∀ᶠ v in 𝓝 0, f v = f 0) ∧ (O.valuation a = O.valuation π → ∀ᶠ v in 𝓝 0, f v = fderiv ℂ f 0 v)
def IsArtinGaloisExistsPred538 : Prop := ∀ (D : PolynomialRingsNs280) Γ Y k r (a b : _ → Fin r → ℂ), ConvexMeasureCellNs8 D Γ Y → (∀ i, CoreArithmeticStepNs2 D Γ 1 k (a · i) ∧ CoreArithmeticStepNs2 D Γ 1 k (b · i)) → AbelianHeightsNs490 D k b →
  (∀ y ∈ D.X, ∀ i j, a y i * b y j = a y j * b y i) → ∃ t : ℂ, ∀ y ∈ D.X, a y = t • b y
def IsPolynomialRingsNeZeroPred12 : Prop := ∀ G (D : PolynomialRingsNs280) B Γ k r (u : _ → Fin r → ℂ) j f, PolynomialRingsNs1532 G D B Γ k u → CoreArithmeticStepNs2 D Γ 1 (k * j) f → W.Int D.X Set.univ j f u ∧
  ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + j) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (u y) Q ≠ 0) ∧
    ∀ y ∈ D.X, f y * eval (u y) Q = eval (u y) P
def CoreArithmeticNs1860 : Prop := ∀ D R c, ArtinGaloisNs818 D R → CoreArithmeticNs782 D R c → ∃ α, MatrixLinearNs1734 (F R) α ∧ MatrixLinearNs1734 (F R) α⁻¹ ∧ ArtinGaloisNs2082 D c α

def IsPolynomialRingsPropPred24 (P : ∀ D : PolynomialRingsNs280, ℕ → Prop) : Prop := ∀ D R, CoreArithmeticNs842 F D R → P D R
def IsMatrixDetCardExistsPred : Prop := IsPolynomialRingsPropPred24 F fun D R => ArtinGaloisNs1780 F D R → IsArtinGaloisExistsPred404 (IsCombinatoricsGraphLePred60 F) D R
def WittSubspaceStruct140 : Prop := ∀ D D' ι R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → IsPolynomialRingsNeZeroPred D → IsPolynomialRingsNeZeroPred D' → MatrixLinearNs1734 R ι → IsMatrixPrimeNormExistsPred4 D D' ι R R → IsArtinGaloisExistsPred404 F D' R → CoreArithmeticNs886 (IsCombinatoricsGraphLePred60 F) D R
def IsArtinGaloisExistsPred568 : Prop := CoreArithmeticNs3728 F → IsArtinGaloisExistsPred504 F → (∀ D R, ArtinGaloisNs818 D R → IsPolynomialRingsNeZeroPred D → CoreArithmeticNs842 F D R ∧ CoreArithmeticNs886 F D R) → ∀ D R, ArtinGaloisNs818 D R → CoreArithmeticNs842 (IsCombinatoricsGraphLePred60 F) D R ∧ CoreArithmeticNs886 (IsCombinatoricsGraphLePred60 F) D R
def IsMatrixLePred6 : Prop := IsPolynomialRingsPropPred24 F fun D R => CoreArithmeticNs886 F D R → ConvexMeasureNs74 (IsCombinatoricsGraphLePred60 F) D (SchemesCurvesStruct258 D) R
def IsArtinGaloisLePred14 : Prop := IsPolynomialRingsPropPred24 F fun D R => ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) j s (f : _ → Fin s → ℂ), ConvexMeasureSitesNs M B → w + r + j + s ≤ B → SchemesCurvesStruct258 D M w η →
  Val F D B η → (∀ i, D.ArtinGaloisNs1316 M (w * j) (f · i)) → AbelianHeightsNs490 D (w * j) f → Val F D B f → CoreArithmeticNs1462 D (PolynomialRingsNs410 (IsCombinatoricsGraphLePred60 F B)) j η f
def IsMatrixDetDerivEqPred : Prop := IsPolynomialRingsPropPred24 F fun D R => ConvexMeasureNs74 F D (SchemesCurvesStruct258 D) R → ∀ B ≥ R, ∀ M w r (η : _ → Fin r → ℂ) β, ConvexMeasureSitesNs M B → w + r ≤ B → SchemesCurvesStruct258 D M w η →
  Val F D B η → W.ComplexAnalyticNs18 D β → CoreArithmeticNs1462 D (PolynomialRingsNs410 (IsCombinatoricsGraphLePred60 F B)) (w * (deriv_eq_zero_lem D + 1) + 1) η fun y I => W.deriv_dvd_lem D β (fun x => η x ∘ I) y ^ w
def IsArtinGaloisExistsPred474 : Prop := ∀ (D : PolynomialRingsNs280) M w r (η : _ → Fin r → ℂ) (T : Finset (Fin r)), 0 < M → 3 ∣ M → SchemesCurvesStruct258 D M w η →
  (∀ i ∈ T, CombinatoricsGraphNs1064.AbelianHeightsNs314 D w (η · i)) → (∀ y ∈ D.X, ∃ i ∈ T, η y i ≠ 0) → D.Base M η (T.image ({·}))
def IsMatrixEqPred46 : Prop := IsPolynomialRingsPropPred24 F fun D R => ConvexMeasureNs74 F D (SchemesCurvesStruct258 D) R → ConvexMeasureNs74 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F)) D ComplexAnalyticNs18 R

def IsPolynomialRingsPropPred60 (P : ∀ (D D' : PolynomialRingsNs280) (_ : Matrix (Fin D'.n) (Fin D.n) ℚ) (_ : IsPolynomialRingsEqPred490 D'.n ℝ), ℕ → ℕ → Prop) : Prop :=
  ∀ D D' α z M' R, ArtinGaloisNs818 D R → ArtinGaloisNs818 D' R → ConvexMeasureSitesNs M' R → MatrixLinearNs1734 R α → IsArtinGaloisEqPred1018 ℝ R z → MatrixLinearNs898 D D' α z → P D D' α z M' R
def CoreArithmeticNs2176 : Prop := IsPolynomialRingsPropPred60 fun D D' α z M' R => ∃ Γ, ConvexMeasureCellNs8 D Γ (F R) ∧ ∀ γ ∈ Γ, ∃ γ' ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M', arithmeticAction γ' z = z ∧
  ∀ y ∈ D.X, ∀ x, coreArithmeticDef_224 (submoduleDef_162 γ' * α - α * submoduleDef_162 γ) (ad D.L ℝ y *ᵥ x) = 0
def IsArtinGaloisExistsPred392 : Prop := IsPolynomialRingsPropPred60 fun D D' α z M' R => ∃ Γ q k G, ConvexMeasureCellNs8 D Γ (F R) ∧ 0 < q ∧ q + k ≤ F R ∧ (∃ y ∈ D.X, G y ≠ 0) ∧ D.ComplexAnalyticNs154 G ∧
  ∀ w f, D'.ArtinGaloisNs1316 M' (q * w) f → CoreArithmeticStepNs2 D Γ 1 (k * w) fun y => G y ^ w * f (submoduleMatrixMatrixDef_2 α *ᵥ y + z)
def IsMatrixExistsPred116 : Prop := IsArtinGaloisExistsPred392 F → IsPolynomialRingsPropPred60 fun D D' α z M' R => ∀ M w w' r r' (θ : _ → Fin r → ℂ) (θ' : _ → Fin r' → ℂ), CoreArithmeticNs842 F D R → ConvexMeasureSitesNs M R →
  w + r + w' + r' ≤ R → ComplexAnalyticNs18 M w θ → ComplexAnalyticNs18 M' w' θ' → Val F D R θ → Val F D' R θ' → IsArtinGaloisEqPred1512 (IsCombinatoricsGraphLePred60 F R) (IsPolynomialRingsExistsPred280 D.X θ fun y => θ' (submoduleMatrixMatrixDef_2 α *ᵥ y + z))

def IsCompactNormExistsPred : Prop := ∀ (D : PolynomialRingsNs280) M k r (θ : _ → Fin r → ℂ), 0 < M → 3 ∣ M → ComplexAnalyticNs18 M k θ → ∀ y ∈ D.X, ∀ O ∈ 𝓝[D.X] y, ∀ᶠ p in 𝓝 (θ y),
  (∀ j (P : MvPolynomial _ ℂ), P.IsHomogeneous j → (∀ x ∈ D.X, eval (θ x) P = 0) → eval p P = 0) → ∃ x ∈ O, ConvexMeasureNs1122 (θ x) p
def IsArtinGaloisExistsPred446 {D : PolynomialRingsNs280} {κ : Type} (σ : ℂ ≃+* ℂ) (η : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) : Prop :=
  ∀ y ∈ D.X, (∃ x ∈ D.X, ConvexMeasureNs1122 (σ ∘ η y) (η x)) ∧ ∃ x ∈ D.X, ConvexMeasureNs1122 (σ ∘ η x) (η y)
def IsArtinGaloisExistsPred564 : Prop := MatrixLinearNs826.IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (c : CoreArithmeticNs3204 D) θ' S, MatrixLinearNs826.CoreArithmeticNs112 D S → IsPreconnected S → c.y' ∈ S → K.CombinatoricsGraphNs80 c k θ θ' → IsArtinGaloisExistsPred446 c.σ θ →
  (∀ x ∈ S, (∀ i, MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D (θ' · i) x) ∧ (∃ y ∈ D.X, ConvexMeasureNs1122 (θ' x) (θ y)) ∧ ∃ I : _ → _, MatrixLinearNs806.deriv_dvd_lem K.toComplexAnalyticNs30 (fun i y => θ' y (I i)) x ≠ 0) →
  ∀ x ∈ S, ∀ y ∈ D.X, ConvexMeasureNs1122 (θ' x) (c.σ ∘ θ y) → ∃ d : CoreArithmeticNs3204 D, d.y = y ∧ MatrixLinearNs826.ArtinGaloisNs1958 K k θ θ' c.σ x d
def IsMatrixLinearNeZeroPred4 : Prop := MatrixLinearNs826.IsArtinGaloisEqPred2076 fun {D} K k {_} θ => ∀ (σ : ℂ ≃+* ℂ) e α N a r (η : _ → Fin r → ℂ), D.CombinatoricsGraphNs366 D.y₀ → ArtinGaloisNs2082 D D.y₀ α → IsSubmoduleEqZeroPred6 D e → 0 < N →
  3 ∣ N → ComplexAnalyticNs18 N (k * a) η → σ Complex.I = Complex.I → (∀ i, σ (D.y₀ i) = D.y₀ i ∧ ∀ j, σ (e i j) = e i j) → ConvexMeasureNs1122 (σ ∘ η D.y₀) (η D.y₀) →
  IsArtinGaloisExistsPred446 σ η → CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a θ) →
  CoreArithmeticNs1462 D (fun z => σ z = z) 1 η (prodDef_104 D a (polynomialRingsDef_184 D α k θ)) → WittSubspaceNs134 σ fun c => K.CombinatoricsGraphNs80 c k θ θ ∧ ∃ t : ℂ, t ≠ 0 ∧ K.CombinatoricsGraphNs80 c (k * a) η (t • η)
structure PolynomialRingsNs2078 (D : PolynomialRingsNs280) where
  w : ℕ → ℕ
  r : ℕ → ℕ
  η : ∀ M, IsPolynomialRingsEqPred490 D.n ℝ → Fin (r M) → ℂ
  bs : ∀ M, 0 < M → 3 ∣ M → w 3 ∣ w M ∧ ComplexAnalyticNs18 M (w M) (η M)
def ArtinGaloisNs636 {D : PolynomialRingsNs280} (K : CoreArithmeticNs812 D) (Y : PolynomialRingsNs2078 D) (N : ℕ) (c : CoreArithmeticNs3204 D) : Prop := K.CombinatoricsGraphNs80 c (Y.w 3) (Y.η 3) (Y.η 3) ∧ ∀ M, 3 ∣ M → M ∣ N → ∃ t : ℂ, t ≠ 0 ∧
  ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i, K.J c (Y.w M) (CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i)) (t • CombinatoricsGraphNs1064.idealIdealDef D γ (Y.w M) (Y.η M · i))
def CoreArithmeticNs3798 {D : PolynomialRingsNs280} (Y : PolynomialRingsNs2078 D) (R : ℕ) : Prop := ∀ B ≥ R, ∀ M, ConvexMeasureSitesNs M B → Y.w M + Y.r M ≤ F B ∧ Val F D B (Y.η M)
def SchemesCurvesNs450 (b : ℕ) (σ : ℂ ≃+* ℂ) : Prop := ∀ z, PolynomialRingsNs410 b z → σ z = z
def IsArtinGaloisEqPred392 : Prop := IsPolynomialRingsPropPred24 F fun D R => D.CombinatoricsGraphNs366 D.y₀ → ConvexMeasureNs74 F D ComplexAnalyticNs18 R → ∀ K Y, CoreArithmeticNs3798 F Y R → ∀ B ≥ R, ∀ N, ConvexMeasureSitesNs N B → ∀ σ, SchemesCurvesNs450 (IsCombinatoricsGraphLePred60 (IsCombinatoricsGraphLePred60 F) B) σ → WittSubspaceNs134 σ (ArtinGaloisNs636 (D := D) K Y N)
def IsAbelianHeightsEqPred958 : Prop := IsPolynomialRingsPropPred24 F fun D R => ∀ K Y, (∀ B ≥ R, ∀ N, ConvexMeasureSitesNs N B → ∀ σ, SchemesCurvesNs450 (F B) σ → WittSubspaceNs134 σ (ArtinGaloisNs636 (D := D) K Y N)) → ∃ C : D.LinearRecurrenceNs6,
  C.r = Y.r ∧ C.θ ≍ Y.η ∧ ∀ B ≥ R, ∀ M, ConvexMeasureSitesNs M B → PolynomialRingsNs410 (IsCombinatoricsGraphLePred60 F B) (C.ζ M) ∧ ∀ T ∈ C.𝒯 M, T.card = 1
def IsNormExistsPred88 : Prop := ∀ (D : PolynomialRingsNs280) c (h : c ∈ matrix_linear_nonempty_lem_12 D.L) (C : LinearRecurrenceNs6 ⟨D.n, D.L, c, h⟩), c ∈ D.X → ∃ (C' : D.LinearRecurrenceNs6) (e : C'.r = C.r), C'.ζ = C.ζ ∧ C'.𝒯 ≍ C.𝒯 ∧
  ∀ M, 0 < M → 3 ∣ M → ‖C'.θ M D.y₀‖ = 1 ∧ (∀ y ∈ D.X, ConvexMeasureNs1122 (C'.θ M y) (C.θ M y ∘ Fin.cast (congrFun e M))) ∧
    ∀ k, ComplexAnalyticNs18 M k (C.θ M) → ComplexAnalyticNs18 M k (C'.θ M)
def IsMatrixLinearEqPred862 : Prop := PolynomialRingsNs712 F → IsArtinGaloisExistsPred320 F → IsArtinGaloisExistsPred52 F → IsArtinGaloisEqPred2226 F → CoreArithmeticNs3728 F → IsArtinGaloisExistsPred504 F → IsArtinGaloisExistsPred392 F → (∀ G, PolynomialRingsNs712 G → F ≤ G → IsMatrixDetCardExistsPred G ∧ WittSubspaceStruct140 G ∧ IsArtinGaloisExistsPred568 G ∧ IsMatrixLePred6 G ∧ IsMatrixEqPred46 G ∧ IsMatrixExistsPred116 G ∧
  IsArtinGaloisEqPred392 G ∧ IsAbelianHeightsEqPred958 G) → IsNormExistsPred88 → IsMatrixLinearExistsPred516 (IsCombinatoricsGraphLePred60^[20] F)
def IsArtinGaloisExistsPred554 : Prop := ∀ (D : PolynomialRingsNs280) R M w r (θ : _ → Fin r → ℂ) β h_step_hyp_11688, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → w + r ≤ R → ComplexAnalyticNs18 M w θ → W.ComplexAnalyticNs18 D β → PolynomialRingsNs410 R h_step_hyp_11688 → IsArtinGaloisEqPred1512 R (IsPolynomialRingsExistsPred280 D.X θ θ) →
  CoreArithmeticNs1462 D (PolynomialRingsNs410 R) (w * (deriv_eq_zero_lem D + 1) + 1) θ (fun y I => W.deriv_dvd_lem D β (fun x => θ x ∘ I) y ^ w) → ∃ (s : ℕ) (ϑ : Fin s → _) (ζ : ℂ) (P : Fin s → MvPolynomial (Fin r) ℂ),
    ArtinGaloisNs80 D.L D.y₀ ϑ M (A 20 R) ζ ∧ h_step_hyp_11688 ∈ IntermediateField.adjoin ℚ {ζ} ∧ (∀ i, PolynomialRingsNs8 (A 1 R) (P i)) ∧
      ∀ y B, IsFrame D.L D.y₀ y B → ConvexMeasureNs1122 (fun i => eval (θ y) (P i)) (ϑ · B)

end PureShimuraBounds.PolynomialRingsNs1402
