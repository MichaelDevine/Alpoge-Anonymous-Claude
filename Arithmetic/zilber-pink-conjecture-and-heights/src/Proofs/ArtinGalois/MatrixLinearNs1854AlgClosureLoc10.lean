import Proofs.ArtinGalois.MatrixLinearNs790CoreArithmeticNs3878
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev AlgClosureLoc10 := IntermediateField ℚ ℂ
abbrev matrix_linear_le_lem_32 (𝔩 : Lie g) : Set (AbelianHeightsNs14 g ℚ) := (𝔩 : Set (AbelianHeightsNs14 g ℚ))
def IsArtinGaloisLePred46 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : ℂ :=
  ∑' n : Fin g → ℤ, let a : Fin g → ℂ := fun j => -(y (.inr j) : ℂ)
    let u : Fin g → ℂ := fun j => n j + a j
    let b : Fin g → ℂ := fun j => (y (.inl j) : ℂ)
    ex (u ⬝ᵥ τ *ᵥ u / 2 + u ⬝ᵥ b - a ⬝ᵥ b / 2)
def ArtinGaloisNs846 (M : ℕ) (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) : Prop := τ ∈ absDef_314 g ∧ FiniteDimensional ℚ k ∧
  ex (1 / (8 * M ^ 2)) ∈ k ∧ ∀ c₀ c, artin_galois_eq_lem_56 M c₀ τ c ∈ k
def PolynomialRingsNs56 (M : ℕ) (k : AlgClosureLoc10) (τ : ArtinGaloisNs1088 g) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i ∈ k ∧ IsIntegral ℤ (s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ i)‖ ≤ Real.exp η
def ConvexMeasureConeNs2 (k : AlgClosureLoc10) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ k, σ a = a
def IsArtinGaloisMemPred (𝔥 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop := ConvexMeasureNs1540 𝔥 τ ∧ ∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ submoduleDef_14 τ
def CoreArithmeticNs2664 (τ : ArtinGaloisNs1088 g) (N : ℕ) : Prop := ∃ 𝔥, IsArtinGaloisMemPred 𝔥 τ ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔥) N
def WittSubspaceNs20 (𝔩 : Lie g) (τ : ArtinGaloisNs1088 g) : Prop := CoreArithmeticNs236 𝔩 τ ∧ 𝔩 ≤ submoduleDef_14 τ ∧ submoduleAbsDef 𝔩 τ = submoduleAbsDef (submoduleDef_14 τ) τ
def MatrixLinearNs946 (𝔫 : Lie g) (t : AbelianHeightsNs14 g ℤ) (τ : ArtinGaloisNs1088 g) : Prop := combinatoricsGraphDef_32 t ∈ 𝔫 ∧
  ∀ A ∈ 𝔫, A * combinatoricsGraphDef_32 t = combinatoricsGraphDef_32 t * A → artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ

def IsPolynomialRingsEqPred : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k η, ArtinGaloisNs846 M k τ → PolynomialRingsNs56 M k τ η →
  ∃ N, CoreArithmeticNs2664 τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def IsPolynomialRingsEqPred1576 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k 𝔫 X, ArtinGaloisNs846 M k τ → CoreArithmeticNs236 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → 𝔫 ≠ ⊥ →
  SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X → ∃ (τ₁ : ArtinGaloisNs1088 g) (k₁ : AlgClosureLoc10), ArtinGaloisNs846 M k₁ τ₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (submoduleDef_14 τ₁) < Module.finrank ℚ (submoduleDef_14 τ) ∧ ∀ N₁, CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ c
def ComplexAnalyticNs108 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∃ c : ℕ, ∀ (τ : ArtinGaloisNs1088 g) k N, ArtinGaloisNs846 M k τ → CoreArithmeticNs2664 τ N →
  PolynomialRingsNs56 M k τ ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (𝔫 : Lie g) (X : ℕ), 𝔫 ≠ ⊥ ∧
    MatrixLinearNs790.IsSubmoduleMatrixAbsExistsPred (matrix_linear_le_lem_32 𝔫) ∧ 𝔫 ≤ submoduleDef_14 τ ∧ ArtinGaloisNs1668 𝔫 τ ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X ∧
      (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c

def MatrixLinearNs96 : Prop := ∀ g, ∀ τ ∈ absDef_314 g, MatrixLinearNs790.ComplexAnalyticNs154 (-J (Fin g) ℤ) (-artinGaloisDef_132 τ) (IsArtinGaloisLePred46 τ)
def IsArtinGaloisMemPred32 : Prop := ∀ g, MatrixLinearNs790.Std (-J (Fin g) ℤ) ∧ ∀ τ ∈ absDef_314 g, MatrixLinearNs790.CoreArithmeticNs1748 (-J (Fin g) ℤ) (-artinGaloisDef_132 τ) (IsArtinGaloisLePred46 τ) ∧
  ∀ y : artinGaloisDef_1040 g → ℚ, IsArtinGaloisLePred46 τ (fun i => (y i : ℝ)) = mvpolyPolyDef_720 τ y
def MatrixLinearNs90 : Prop := ∀ g, ∀ τ ∈ absDef_314 g, MatrixLinearNs790.IsSumMatrixExistsPred g (-J (Fin g) ℤ) (IsArtinGaloisLePred46 τ)
def CoreArithmeticNs3954 : Prop := ∀ g, ConvexMeasureNs412 fun M => ∀ (τ : ArtinGaloisNs1088 g) k σ, ArtinGaloisNs846 M k τ → ConvexMeasureConeNs2 k σ →
  ∃ u, SchemesCurvesNs244 σ τ τ u ∧ (TensorLiouvilleNs68 4 (u 4) 1 ∨ TensorLiouvilleNs68 4 (u 4) (-1))
def MatrixLinearNs68 : Prop := ∀ g σ (τ : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ u → (TensorLiouvilleNs68 4 (u 4) 1 ∨ TensorLiouvilleNs68 4 (u 4) (-1)) →
  ∀ N : ℕ, 0 < N → MatrixLinearNs790.IsMatrixMatrixEqPred6 (-artinGaloisDef_132 τ) N (u N)
def ArtinGaloisNs2546 : Prop := ∀ g σ (τ : ArtinGaloisNs1088 g) u (N : ℕ), SchemesCurvesNs244 σ τ τ u → 0 < N →
  MatrixLinearNs790.ConvexMeasureNs92 (-J (Fin g) ℤ) (IsArtinGaloisLePred46 τ) N σ (u (2 * N ^ 2)) ∧ ∀ 𝔩, WittSubspaceNs20 𝔩 τ → MatrixLinearNs790.IsMatrixMatrixExistsPred4 (matrix_linear_le_lem_32 𝔩) N (u N)
def ArtinGaloisNs678 : Prop := ∀ g (γ : IsMultiplicativeSpectrumPoint g) (τ : ArtinGaloisNs1088 g), (∀ N, CoreArithmeticNs2664 τ N → CoreArithmeticNs2664 (arithmeticAction γ.1 τ) N) ∧ ∀ M c 𝒯 k, Base g M c 𝒯 → 0 < M →
  ArtinGaloisNs846 M k τ → ArtinGaloisNs846 M k (arithmeticAction γ.1 τ) ∧ ∀ η, PolynomialRingsNs56 M k τ η → PolynomialRingsNs56 M k (arithmeticAction γ.1 τ) η
def CoreArithmeticNs2394 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < c → ∃ C : ℝ, ∀ (τ : ArtinGaloisNs1088 g) k η, CombinatoricsGraphNs10 c τ → ArtinGaloisNs846 M k τ →
  PolynomialRingsNs56 M k τ η → ∀ i j, |artinGaloisDef_132 τ i j| ≤ C * ((Module.finrank ℚ k + 1) * η + 1)
def MatrixLinearNs628 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ →
  (∀ N, CombinatoricsGraphNs10 c τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N → MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → MatrixLinearNs790.ConvexMeasurePermNs (matrix_linear_le_lem_32 𝔩) X → ∃ N : ℕ, SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def CombinatoricsGraphNs1000 : Prop := ∀ g, ∀ τ ∈ absDef_314 g, (∃ N, CoreArithmeticNs2664 τ N) ∧ (∀ 𝔥, IsArtinGaloisMemPred 𝔥 τ → finrankDef_12 𝔥 τ = sd τ) ∧ (∃ 𝔩, WittSubspaceNs20 𝔩 τ) ∧
  (∀ 𝔩, WittSubspaceNs20 𝔩 τ → ∀ A ∈ submoduleDef_14 τ, ∃ B ∈ 𝔩, artinGaloisDef_132 τ * toR (A - B) = toR (A - B) * artinGaloisDef_132 τ) ∧
  ∀ 𝔫 : Lie g, MatrixLinearNs790.IsSubmoduleMatrixAbsExistsPred (matrix_linear_le_lem_32 𝔫) → 𝔫 ≤ submoduleDef_14 τ → ArtinGaloisNs1668 𝔫 τ → CoreArithmeticNs236 𝔫 τ
def MatrixLinearNs2260 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), CombinatoricsGraphNs10 c τ → WittSubspaceNs20 𝔩 τ →
  SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) N → N ≤ X → MatrixLinearNs790.ConvexMeasurePermNs (MatrixLinearNs790.InjTypeclass (-artinGaloisDef_132 τ)) X → ∃ N', CoreArithmeticNs2664 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def IsArtinGaloisEqPred1950 : Prop := IsConvexMeasureEqPred2 → IsArtinGaloisExistsPred504 → ArtinGaloisNs94 → MatrixLinearNs992 → PolynomialRingsNs1912 → IsArtinGaloisMemPred32 → MatrixLinearNs90 → MatrixLinearNs790.CoreArithmeticNs646 → MatrixLinearNs790.MatrixLinearNs238 → MatrixLinearNs790.ArtinGaloisNs896 →
  CoreArithmeticNs3954 → MatrixLinearNs68 → ArtinGaloisNs2546 → ArtinGaloisNs678 → CoreArithmeticNs2394 → CombinatoricsGraphNs1000 → MatrixLinearNs2260 → IsPolynomialRingsEqPred

def PolynomialRingsNs120 : Prop := ∀ g (𝔫 : Lie g) τ (X : ℕ) (t : AbelianHeightsNs14 g ℤ), ArtinGaloisNs1668 𝔫 τ → 0 < X → combinatoricsGraphDef_32 t ∈ 𝔫 →
  (∀ Y ∈ 𝔫, (((X : ℚ) • combinatoricsGraphDef_32 (J (Fin g) ℤ) - combinatoricsGraphDef_32 t) * Y).trace = 0) → ∃ τ₁ ∈ submoduleAbsDef 𝔫 τ, MatrixLinearNs946 𝔫 t τ₁
def CoreArithmeticNs124 : Prop := ∀ g (u u' : ℕ → AbelianHeightsNs14 g ℤ) (𝔩 h_step_hyp_27536 : Lie g), (∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1) →
  CombinatoricsGraphNs26 u (matrix_linear_le_lem_32 𝔩) (matrix_linear_le_lem_32 h_step_hyp_27536) → Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 →
  CombinatoricsGraphNs26 u' (matrix_linear_le_lem_32 h_step_hyp_27536) (matrix_linear_le_lem_32 𝔩) ∧ ∀ X D, SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔩) X → SchemesCurvesNs30 (matrix_linear_le_lem_32 h_step_hyp_27536) D → SchemesCurvesNs30 (matrix_linear_le_lem_32 h_step_hyp_27536) X
def MatrixLinearNs352 : Prop := ∀ g σ (τ τ₁ : ArtinGaloisNs1088 g) u 𝔫 t X, SchemesCurvesNs244 σ τ τ u → CoreArithmeticNs236 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X → τ₁ ∈ submoduleAbsDef 𝔫 τ →
  MatrixLinearNs946 𝔫 t τ₁ → ∃ h_step_hyp_35684 t' τ₁' u₁, CoreArithmeticNs236 h_step_hyp_35684 τ ∧ SchemesCurvesNs30 (matrix_linear_le_lem_32 h_step_hyp_35684) X ∧ τ₁' ∈ submoduleAbsDef h_step_hyp_35684 τ ∧ SchemesCurvesNs244 σ τ₁ τ₁' u₁ ∧
    MatrixLinearNs946 h_step_hyp_35684 t' τ₁' ∧ (t' * t').trace = (t * t).trace
def IsArtinGaloisExistsPred314 : Prop := ∀ g (c : ℝ), 0 < c → ∃ C : ℝ, ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : IsMultiplicativeSpectrumPoint g) D v, CombinatoricsGraphNs10 c τ → ArtinGaloisNs1668 𝔫 τ →
  ArtinGaloisNs1668 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ submoduleAbsDef 𝔫 τ → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ') → MatrixLinearNs80 𝔷 D v →
  ∀ a b i j, |((γ.1 * matrix_linear_exists_lem_20 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def IsArtinGaloisExistsPred344 : Prop := ∀ g (𝔫 : Lie g) t τ₁ τ₂, ArtinGaloisNs1668 𝔫 τ₁ → τ₂ ∈ submoduleAbsDef 𝔫 τ₁ → MatrixLinearNs946 𝔫 t τ₁ → MatrixLinearNs946 𝔫 t τ₂ → τ₂ = τ₁
def PolynomialRingsNs1402 : Prop := ∀ g (c : ℝ), 0 < c → ∃ κ : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (X Y : ℕ), CombinatoricsGraphNs10 c τ → ∃ S : Finset (ArtinGaloisNs1088 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : IsMultiplicativeSpectrumPoint g), CoreArithmeticNs236 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X → τ' ∈ submoduleAbsDef 𝔫 τ → MatrixLinearNs946 𝔫 t τ' →
    |(t * t).trace| ≤ Y → CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ') → arithmeticAction γ.1 τ' ∈ S
def PolynomialRingsNs736 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∃ C : ℕ, ∀ (τ : ArtinGaloisNs1088 g) (k : AlgClosureLoc10) (S : Finset (ArtinGaloisNs1088 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, ConvexMeasureConeNs2 k σ → ∃ (τ' : ArtinGaloisNs1088 g) (u : _) (γ : IsMultiplicativeSpectrumPoint g), SchemesCurvesNs244 σ τ τ' u ∧ arithmeticAction γ.1 τ' ∈ S) →
  ∃ k₁, ArtinGaloisNs846 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def PolynomialRingsNs16 : Prop := ∀ g (𝔫 : Lie g) t τ τ₁, CoreArithmeticNs236 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → 𝔫 ≠ ⊥ → τ₁ ∈ submoduleAbsDef 𝔫 τ → MatrixLinearNs946 𝔫 t τ₁ → submoduleDef_14 τ₁ < submoduleDef_14 τ
def MatrixLinearNs2380 : Prop := ∀ g, ∃ κ : ℕ, ∀ (𝔫 : Lie g) τ τ₁ X N₁, ArtinGaloisNs1668 𝔫 τ → 𝔫 ≤ submoduleDef_14 τ → τ₁ ∈ submoduleAbsDef 𝔫 τ → SchemesCurvesNs30 (matrix_linear_le_lem_32 𝔫) X →
  CoreArithmeticNs2664 τ₁ N₁ → ∃ N, CoreArithmeticNs2664 τ N ∧ N ≤ (X + N₁ + 2) ^ κ
def IsMatrixLinearEqPred524 : Prop := IsConvexMeasureEqPred2 → IsArtinGaloisExistsPred504 → ArtinGaloisNs94 → PolynomialRingsNs2336 → IsAbsExistsPred70 → CoreArithmeticNs3954 → ArtinGaloisNs678 → PolynomialRingsNs120 → MatrixLinearNs352 → PolynomialRingsNs1402 → PolynomialRingsNs736 → PolynomialRingsNs16 → MatrixLinearNs2380 → IsPolynomialRingsEqPred1576
def MatrixLinearNs756 : Prop := (∀ g M d (τ : ArtinGaloisNs1088 g), 0 < M → τ ∈ absDef_314 g → (PolynomialRingsDegreesNs ⊥ M d τ → 0 < d ∧ ∃ k, ArtinGaloisNs846 M k τ ∧
    Module.finrank ℚ k ≤ 8 * M ^ 2 * d)) ∧
  ∀ a : ℕ, ∃ b : ℕ, ∀ d N : ℕ, (N : ℝ) ≤ (d * Real.log (3 * N) + 2) ^ a → N ≤ (d + 2) ^ b
def IsZetaLseriesEqPred : Prop := CombinatoricsGraphNs1000 → MatrixLinearNs756 → IsPolynomialRingsEqPred → IsPolynomialRingsEqPred1576 → ComplexAnalyticNs108 → IsArtinGaloisEqPred1432

end MatrixLinearNs2372.MatrixLinearNs1854
