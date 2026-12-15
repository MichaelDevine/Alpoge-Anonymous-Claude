import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040

noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def toC (A : AbelianHeightsNs14 g ℝ) : AbelianHeightsNs14 g ℂ := A.map ofReal
def core_arithmetic_le_lem (𝔩 : Lie g) : Submodule ℂ (AbelianHeightsNs14 g ℂ) := Submodule.span ℂ ((fun A => toC (toR A)) '' (𝔩 : Set (AbelianHeightsNs14 g ℚ)))
def matrixMatrixDef_250 (τ : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℝ := -(J (Fin g) ℝ * artinGaloisDef_132 τ)
def IsPolynomialRingsExistsPred102 (τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := τ.map (starRingEnd ℂ)
def co (τ₀ τ : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := (τ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ - (τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹
def matrixLinearDef_1386 (τ₀ s : ArtinGaloisNs1088 g) : ArtinGaloisNs1088 g := IsPolynomialRingsExistsPred102 τ₀ + ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s)⁻¹
def IsMvpolyPolyMvpolyLePred2 (τ₀ s : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℂ := matrixDef_106 (IsPolynomialRingsExistsPred102 τ₀) * s * matrixDef_792 (IsPolynomialRingsExistsPred102 τ₀)
def matrixLinearDef_416 (τ₀ s : ArtinGaloisNs1088 g) : AbelianHeightsNs14 g ℝ := (IsMvpolyPolyMvpolyLePred2 τ₀ s).map fun z => 2 * z.re
open scoped ComplexOrder in
def matrix_linear_eq_lem_10600 (τ₀ : ArtinGaloisNs1088 g) : Set (ArtinGaloisNs1088 g) := {s | s.IsSymm ∧
  ((1 / 4 : ℂ) • ((τ₀.map im)⁻¹).map ofReal - sᴴ * (τ₀.map im).map ofReal * s).PosDef}
def slice (𝔩 : Lie g) (τ₀ : ArtinGaloisNs1088 g) : Submodule ℂ (ArtinGaloisNs1088 g) := Submodule.span ℂ {s | s.IsSymm ∧ IsMvpolyPolyMvpolyLePred2 τ₀ s ∈ core_arithmetic_le_lem 𝔩}
def MatrixLinearNs80 (𝔩 : Lie g) (N : ℕ) (v : PlacedSiteTensor g ℤ) : Prop := 0 < N ∧
  ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A)) * Y).trace = 0
def CoreArithmeticNs3204 (α : AbelianHeightsNs14 g ℚ) (𝔩 h_step_hyp_27536 : Lie g) : Prop := ∀ A, A ∈ 𝔩 ↔ α * A * α⁻¹ ∈ h_step_hyp_27536
def witt_subspace_exists_lem_2 (S : Matrix (Fin g) (Fin g) ℝ) : AbelianHeightsNs14 g ℝ := fromBlocks 0 S 0 0

def coefficientNorm : Prop := ∀ g, (∀ τ ∈ absDef_314 g, artinGaloisDef_132 τ * artinGaloisDef_132 τ = -1 ∧ PolynomialRingsNs660 (artinGaloisDef_132 τ) ∧ (matrixMatrixDef_250 τ).PosDef ∧ (matrixMatrixDef_250 τ).det = 1 ∧
  ∀ A, IsSubmoduleEqPred8 τ A ↔ A = artinGaloisDef_132 τ) ∧ Set.InjOn artinGaloisDef_132 (absDef_314 g) ∧ ContinuousOn artinGaloisDef_132 (absDef_314 g) ∧ (absDef_314 g).Nonempty
def ArtinGaloisNs94 : Prop := ∀ g, (∀ (γ : AbelianHeightsNs14 g ℤ) τ, arithmeticAction γ τ = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ) τ) ∧
  (∀ γ : IsMultiplicativeSpectrumPoint g, combinatoricsGraphDef_32 γ.1 ∈ symplecticGroup (Fin g) ℚ ∧ ∀ τ ∈ absDef_314 g, (den γ.1 τ).det ≠ 0 ∧
    ∀ δ : IsMultiplicativeSpectrumPoint g, den (δ * γ).1 τ = den δ.1 (arithmeticAction γ.1 τ) * den γ.1 τ) ∧
  (∀ τ : ArtinGaloisNs1088 g, artinGaloisDef_1512 1 τ = τ ∧ artinGaloisDef_1512 (-1) τ = τ) ∧
  ∀ α ∈ symplecticGroup (Fin g) ℚ, ContinuousOn (artinGaloisDef_1512 α) (absDef_314 g) ∧ ∀ τ ∈ absDef_314 g, artinGaloisDef_1512 α τ ∈ absDef_314 g ∧
    artinGaloisDef_132 (artinGaloisDef_1512 α τ) = toR α * artinGaloisDef_132 τ * (toR α)⁻¹ ∧
    ∀ β ∈ symplecticGroup (Fin g) ℚ, artinGaloisDef_1512 (β * α) τ = artinGaloisDef_1512 β (artinGaloisDef_1512 α τ)
def ArtinGaloisNs1838 : Prop := ∀ g, (∀ U : Submodule ℚ (AbelianHeightsNs14 g ℚ), Module.finrank ℝ (submoduleDef_216 (U : Set (AbelianHeightsNs14 g ℚ))) = Module.finrank ℚ U ∧
    ∃ T : Finset (AbelianHeightsNs14 g ℚ), ∀ A, A ∈ U ↔ ∀ B ∈ T, (B * A).trace = 0) ∧
  (∀ (T : Set (AbelianHeightsNs14 g ℚ)) (Y : AbelianHeightsNs14 g ℝ), Y ∈ submoduleDef_216 {A | ∀ B ∈ T, (B * A).trace = 0} ↔
    ∀ B ∈ T, (toR B * Y).trace = 0) ∧
  ∀ (𝔩 : Lie g), (∀ Y Z : AbelianHeightsNs14 g ℝ, toC Y + I • toC Z ∈ core_arithmetic_le_lem 𝔩 ↔ Y ∈ matrixLinearDef_666 𝔩 ∧ Z ∈ matrixLinearDef_666 𝔩) ∧
    (∀ A, toR A ∈ matrixLinearDef_666 𝔩 ↔ A ∈ 𝔩) ∧ (∀ Y ∈ matrixLinearDef_666 𝔩, ∀ Z ∈ matrixLinearDef_666 𝔩, Y * Z - Z * Y ∈ matrixLinearDef_666 𝔩) ∧
    matrixLinearDef_666 𝔩 ≤ (matrixLinearDef_666 𝔩).topologicalClosure ∧ (matrixLinearDef_666 𝔩 : Set (AbelianHeightsNs14 g ℝ)) ⊆ closure (toR '' (𝔩 : Set (AbelianHeightsNs14 g ℚ)))
def ConvexMeasureNs386 : Prop := ∀ g, (∀ 𝒮 : Set (Lie g), matrixLinearDef_666 (sInf 𝒮) = ⨅ 𝔥 ∈ 𝒮, matrixLinearDef_666 𝔥) ∧
  (∃ 𝔰 : Lie g, (∀ A, A ∈ 𝔰 ↔ PolynomialRingsNs660 A) ∧ ∀ Y, Y ∈ matrixLinearDef_666 𝔰 ↔ PolynomialRingsNs660 Y) ∧
  (∀ (𝔩 : Lie g) Y, Y ∈ matrixLinearDef_666 𝔩.normalizer ↔ ∀ A ∈ 𝔩, Y * toR A - toR A * Y ∈ matrixLinearDef_666 𝔩) ∧
  (∀ T : Set (AbelianHeightsNs14 g ℚ), ∃ 𝔷 : Lie g, (∀ A, A ∈ 𝔷 ↔ ∀ B ∈ T, A * B = B * A) ∧
    ∀ Y, Y ∈ matrixLinearDef_666 𝔷 ↔ ∀ B ∈ T, Y * toR B = toR B * Y) ∧
  ∀ τ ∈ absDef_314 g, ConvexMeasureNs1540 (submoduleDef_14 τ) τ ∧ ∀ 𝔥, artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 → submoduleDef_14 τ ≤ 𝔥
def MatrixLinearNs992 : Prop := ∀ g (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ → (∀ Y ∈ matrixLinearDef_666 𝔩, artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩) ∧
  (∀ Y ∈ matrixLinearDef_666 𝔩, (∀ Z ∈ matrixLinearDef_666 𝔩, (Y * Z).trace = 0) → Y = 0) ∧ (∃ N, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N) ∧
  (∀ N, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N ↔ ∃ v, MatrixLinearNs80 𝔩 N v) ∧
  (∃ A ∈ matrixLinearDef_666 𝔩, ∀ Y ∈ matrixLinearDef_666 𝔩, (artinGaloisDef_132 τ - A) * Y = Y * (artinGaloisDef_132 τ - A) ∧ ((artinGaloisDef_132 τ - A) * Y).trace = 0) ∧
  ∀ N v, MatrixLinearNs80 𝔩 N v → let e := matrix_linear_exists_lem_20 (v.map (Int.cast : ℤ → ℝ))
    (∀ Y, e Y ∈ matrixLinearDef_666 𝔩) ∧ (∀ Y ∈ matrixLinearDef_666 𝔩, e Y = (N : ℝ) • Y) ∧ (∀ Y Z, (e Y * Z).trace = (Y * e Z).trace) ∧
    ∀ Y, e (artinGaloisDef_132 τ * Y - Y * artinGaloisDef_132 τ) = artinGaloisDef_132 τ * e Y - e Y * artinGaloisDef_132 τ
def PolynomialRingsNs2206 : Prop := ∀ g, ∀ τ₀ ∈ absDef_314 g, (∀ τ ∈ absDef_314 g, co τ₀ τ ∈ matrix_linear_eq_lem_10600 τ₀ ∧ matrixLinearDef_1386 τ₀ (co τ₀ τ) = τ) ∧
  (∀ s ∈ matrix_linear_eq_lem_10600 τ₀, matrixLinearDef_1386 τ₀ s ∈ absDef_314 g ∧ co τ₀ (matrixLinearDef_1386 τ₀ s) = s ∧ ((τ₀ - IsPolynomialRingsExistsPred102 τ₀)⁻¹ + s).det ≠ 0) ∧
  co τ₀ τ₀ = 0 ∧ Convex ℝ (matrix_linear_eq_lem_10600 τ₀) ∧ (∃ O, IsOpen O ∧ matrix_linear_eq_lem_10600 τ₀ = O ∩ {s | s.IsSymm}) ∧
  ContinuousOn (co τ₀) (absDef_314 g) ∧ ContinuousOn (matrixLinearDef_1386 τ₀) (matrix_linear_eq_lem_10600 τ₀)
def CoreArithmeticNs1968 : Prop := ∀ g, ∀ τ₀ ∈ absDef_314 g, (∀ s : ArtinGaloisNs1088 g, s.IsSymm → PolynomialRingsNs660 (matrixLinearDef_416 τ₀ s) ∧ matrixLinearDef_416 τ₀ s ∈ norm_sum_le_lem τ₀) ∧
  (∀ Y ∈ norm_sum_le_lem τ₀, PolynomialRingsNs660 Y → ∃! s : ArtinGaloisNs1088 g, s.IsSymm ∧ matrixLinearDef_416 τ₀ s = Y) ∧
  (∀ s ∈ matrix_linear_eq_lem_10600 τ₀, artinGaloisDef_132 (matrixLinearDef_1386 τ₀ s) * (1 + matrixLinearDef_416 τ₀ s) = (1 + matrixLinearDef_416 τ₀ s) * artinGaloisDef_132 τ₀ ∧
    (matrixMatrixDef_250 τ₀ * (1 - matrixLinearDef_416 τ₀ s * matrixLinearDef_416 τ₀ s)).PosDef) ∧
  ∀ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 τ₀ → (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ matrixLinearDef_416 τ₀ s ∈ matrixLinearDef_666 𝔩) ∧
    (∀ s, s ∈ slice 𝔩 τ₀ ↔ s.IsSymm ∧ IsMvpolyPolyMvpolyLePred2 τ₀ s ∈ core_arithmetic_le_lem 𝔩) ∧
    Module.finrank ℂ (slice 𝔩 τ₀) = finrankDef_12 𝔩 τ₀ ∧ Module.finrank ℝ ↥(matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀) = 2 * finrankDef_12 𝔩 τ₀
def PolyMatrixStruct : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (Q Y : Matrix κ κ ℝ), Q.PosDef → (Q * Y).IsSymm →
  (Q * (1 - Y * Y)).PosDef → ∃ q : Polynomial ℝ,
    Y = ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) * Polynomial.aeval ((2 : ℝ) • Y * (1 - Y * Y)⁻¹) q
def MatrixLinearNs368 : Prop := ∀ g (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → ∀ τ ∈ absDef_314 g, τ ∈ submoduleAbsDef 𝔩 τ₀ ↔ co τ₀ τ ∈ slice 𝔩 τ₀
def MatrixLinearNs2856 : Prop := ∀ g (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ → τ₀ ∈ submoduleAbsDef 𝔩 τ₀ ∧
  (∀ τ ∈ submoduleAbsDef 𝔩 τ₀, ArtinGaloisNs1668 𝔩 τ ∧ submoduleAbsDef 𝔩 τ = submoduleAbsDef 𝔩 τ₀ ∧ finrankDef_12 𝔩 τ = finrankDef_12 𝔩 τ₀) ∧
  (∀ τ ∈ absDef_314 g, τ ∈ closure (submoduleAbsDef 𝔩 τ₀) → τ ∈ submoduleAbsDef 𝔩 τ₀) ∧
  (∀ h_step_hyp_27536, ArtinGaloisNs1668 h_step_hyp_27536 τ₀ → (submoduleAbsDef 𝔩 τ₀ ⊆ submoduleAbsDef h_step_hyp_27536 τ₀ ↔ matrixLinearDef_666 𝔩 ⊓ norm_sum_le_lem τ₀ ≤ matrixLinearDef_666 h_step_hyp_27536) ∧
    (submoduleAbsDef 𝔩 τ₀ ⊆ submoduleAbsDef h_step_hyp_27536 τ₀ → finrankDef_12 𝔩 τ₀ ≤ finrankDef_12 h_step_hyp_27536 τ₀ ∧ (finrankDef_12 h_step_hyp_27536 τ₀ ≤ finrankDef_12 𝔩 τ₀ → submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef h_step_hyp_27536 τ₀))) ∧
  ∀ (O : Set (ArtinGaloisNs1088 g)) (𝒳 : Set (Set (ArtinGaloisNs1088 g))), IsOpen O → τ₀ ∈ O → 𝒳.Finite →
    (∀ X ∈ 𝒳, ∃ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' ∧ X = submoduleAbsDef h_step_hyp_27536 τ') → O ∩ submoduleAbsDef 𝔩 τ₀ ⊆ ⋃₀ 𝒳 → ∃ X ∈ 𝒳, submoduleAbsDef 𝔩 τ₀ ⊆ X
def PolynomialRingsNs1912 : Prop := ∀ g (𝔩 : Lie g) τ, (ArtinGaloisNs1668 𝔩 τ → ∃ h_step_hyp_23472 ≤ 𝔩, CoreArithmeticNs236 h_step_hyp_23472 τ ∧ submoduleAbsDef h_step_hyp_23472 τ = submoduleAbsDef 𝔩 τ ∧ 𝔩 ≤ h_step_hyp_23472.normalizer) ∧
  (CoreArithmeticNs236 𝔩 τ → (∀ τ₁ ∈ submoduleAbsDef 𝔩 τ, CoreArithmeticNs236 𝔩 τ₁) ∧
    (∀ A ∈ 𝔩, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔩, ∃ B ∈ 𝔩, C = A * B - B * A}) ∧
    ∀ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' → submoduleAbsDef 𝔩 τ ⊆ submoduleAbsDef h_step_hyp_27536 τ' → 𝔩 ≤ h_step_hyp_27536)
def ArtinGaloisNs2432 : Prop := ∀ g (τ : ArtinGaloisNs1088 g), (∀ 𝔥 : Lie g, τ ∈ IsAbsExistsPred6 𝔥 → ∃ h_step_hyp_41076, ConvexMeasureNs1540 h_step_hyp_41076 τ ∧ IsAbsExistsPred6 h_step_hyp_41076 = IsAbsExistsPred6 𝔥) ∧
  (∀ 𝔥 : Lie g, ConvexMeasureNs1540 𝔥 τ → ArtinGaloisNs1668 𝔥 τ ∧ IsAbsExistsPred6 𝔥 = submoduleAbsDef 𝔥 τ ∧ (∀ τ', τ' ∈ IsAbsExistsPred6 𝔥 ↔ ArtinGaloisNs1668 𝔥 τ') ∧
    (∀ τ', τ' ∈ IsAbsExistsPred6 𝔥 ↔ ConvexMeasureNs1540 𝔥 τ') ∧ sd τ ≤ finrankDef_12 𝔥 τ ∧ (finrankDef_12 𝔥 τ ≤ sd τ → slice 𝔥 τ = slice (submoduleDef_14 τ) τ)) ∧
  (∀ 𝔩 : Lie g, ArtinGaloisNs1668 𝔩 τ → ∃ 𝔥, ConvexMeasureNs1540 𝔥 τ ∧ submoduleAbsDef 𝔩 τ ⊆ IsAbsExistsPred6 𝔥 ∧ submoduleDef_14 τ ≤ 𝔥 ∧
    finrankDef_12 𝔥 τ + Module.finrank ℂ ↥(slice 𝔩 τ ⊓ slice (submoduleDef_14 τ) τ) = sd τ + finrankDef_12 𝔩 τ) ∧
  (τ ∈ absDef_314 g → ArtinGaloisNs1668 ⊥ τ ∧ submoduleAbsDef ⊥ τ = {τ} ∧ ∃ 𝔰, ConvexMeasureNs1540 𝔰 τ ∧ IsAbsExistsPred6 𝔰 = absDef_314 g ∧ finrankDef_12 𝔰 τ = g * (g + 1) / 2)
def PolynomialRingsNs2336 : Prop := ∀ g, ∀ α ∈ symplecticGroup (Fin g) ℚ, (∀ 𝔩, ∃ h_step_hyp_27536, CoreArithmeticNs3204 α 𝔩 h_step_hyp_27536) ∧
  (∀ τ ∈ absDef_314 g, CoreArithmeticNs3204 α (submoduleDef_14 τ) (submoduleDef_14 (artinGaloisDef_1512 α τ)) ∧ sd (artinGaloisDef_1512 α τ) = sd τ ∧ (CombinatoricsGraphNs366 τ → CombinatoricsGraphNs366 (artinGaloisDef_1512 α τ))) ∧
  ∀ 𝔩 h_step_hyp_27536, CoreArithmeticNs3204 α 𝔩 h_step_hyp_27536 → Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 ∧
    (∀ γ : IsMultiplicativeSpectrumPoint g, α = combinatoricsGraphDef_32 γ.1 → ∀ N, SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N → SchemesCurvesNs30 (h_step_hyp_27536 : Set (AbelianHeightsNs14 g ℚ)) N) ∧
    ∀ τ ∈ absDef_314 g, (ArtinGaloisNs1668 𝔩 τ → ArtinGaloisNs1668 h_step_hyp_27536 (artinGaloisDef_1512 α τ)) ∧ (CoreArithmeticNs236 𝔩 τ → CoreArithmeticNs236 h_step_hyp_27536 (artinGaloisDef_1512 α τ)) ∧
      (ConvexMeasureNs1540 𝔩 τ → ConvexMeasureNs1540 h_step_hyp_27536 (artinGaloisDef_1512 α τ)) ∧ artinGaloisDef_1512 α '' submoduleAbsDef 𝔩 τ = submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 α τ) ∧ finrankDef_12 h_step_hyp_27536 (artinGaloisDef_1512 α τ) = finrankDef_12 𝔩 τ
def IsMatrixLinearIffPred70 : Prop := ∀ g (𝔩 : Lie g) N v τ₀, ArtinGaloisNs1668 𝔩 τ₀ → MatrixLinearNs80 𝔩 N v → ∀ τ ∈ absDef_314 g,
  (WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ↔ ArtinGaloisNs1668 𝔩 τ)
def ArtinGaloisNs1378 : Prop := ∀ g (𝔩 : Lie g) τ (S : Matrix (Fin g) (Fin g) ℝ), ArtinGaloisNs1668 𝔩 τ → witt_subspace_exists_lem_2 S ∈ matrixLinearDef_666 𝔩 →
  ∀ z : ℂ, τ + z • S.map ofReal ∈ absDef_314 g → τ + z • S.map ofReal ∈ submoduleAbsDef 𝔩 τ
def IsAbsMemPred16 : Prop := ∀ g (𝔥 : Lie g) τ, ConvexMeasureNs1540 𝔥 τ → τ ∈ closure {x ∈ IsAbsExistsPred6 𝔥 | CombinatoricsGraphNs366 x}
def IsAbsEqZeroPred16 : Prop := ∀ g, {τ : ArtinGaloisNs1088 g | CombinatoricsGraphNs366 τ}.Countable ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs366 τ → sd τ = 0

end MatrixLinearNs2372
