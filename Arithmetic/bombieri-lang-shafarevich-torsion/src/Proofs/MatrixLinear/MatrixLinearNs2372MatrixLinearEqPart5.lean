import Proofs.MatrixLinear.MatrixLinearNs2372DiffOnDiff
import Proofs.ArtinGalois.MatrixLinearNs2372Closed2

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def IsMatrixLinearEqPred1004 (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ →
  Subvariety (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) ∧ dim (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ)) = finrankDef_12 𝔩 τ
def IsMvpolyPolyEqZeroPred22 (B : Set (ArtinGaloisNs1088 g)) : Prop := ∀ M', ∀ f ∈ artinGaloisDef_872 M', ∀ f' ∈ artinGaloisDef_872 M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def IsMatrixLinearEqZeroPred (M : ℕ) (B : Set (ArtinGaloisNs1088 g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ artinGaloisDef_872 M', ∀ f' ∈ artinGaloisDef_872 M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def CoreArithmeticNs206 (M : ℕ) (B : Set (ArtinGaloisNs1088 g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → IsMultiplicativeSpectrumPoint g),
    (∀ i, γ i ∈ artin_galois_exists_of_submodule_lem g M ∧ ∀ τ ∈ B, arithmeticAction (γ i).1 τ ∈ B) ∧ ∀ Y : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 Y →
      A * Y - Y * A = ∑ i, c i • (combinatoricsGraphDef_32 (γ i).1 * Y * combinatoricsGraphDef_32 (γ i)⁻¹.1 - Y)
def IsMatrixLinearExistsPred48 (g M : ℕ) : Prop := ∀ W : Set (ArtinGaloisNs1088 g), Subvariety (artinGaloisDef_872 M) W →
  ∃ (B : Set (ArtinGaloisNs1088 g)) (h : ArtinGaloisNs1088 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ artinGaloisDef_872 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) B) ∧ IsMvpolyPolyEqZeroPred22 B ∧ (∀ τ ∈ B, CoreArithmeticNs236 𝔩 τ ∧ B ⊆ submoduleAbsDef 𝔩 τ) ∧ CoreArithmeticNs206 M B 𝔩
theorem matrix_linear_eq_lem_13048 : ArtinGaloisStruct436 = ∀ g, ConvexMeasureNs412 (IsMatrixLinearEqPred1004 g) := rfl
theorem matrix_linear_eq_lem_392 : WittSubspaceNs26 = ∀ g, ConvexMeasureNs412 (IsMatrixLinearExistsPred48 g) := rfl
def WittSubspaceNs764 (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, ConvexMeasureCellNs8 g M' 𝒯
def IsMatrixLinearExistsPred124 (σ : ℂ ≃+* ℂ) (u : ℕ → AbelianHeightsNs14 g ℤ) (N : ℕ) (τ τ' : ArtinGaloisNs1088 g) : Prop :=
  ∃ u₁, SchemesCurvesNs244 σ τ τ' u₁ ∧ TensorLiouvilleNs68 N (u₁ N) (u N)
def IsMatrixLinearExistsPred466 (σ : ℂ ≃+* ℂ) (u : ℕ → AbelianHeightsNs14 g ℤ) (B X : Set (ArtinGaloisNs1088 g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, IsMatrixLinearExistsPred124 σ u N τ τ'
def GeneralPosition (X : Set (ArtinGaloisNs1088 g)) (x : ArtinGaloisNs1088 g) : Prop := x ∈ X ∧ ∀ γ : IsMultiplicativeSpectrumPoint g, arithmeticAction γ.1 x ∈ X → arithmeticAction γ.1 '' X = X

def IsMatrixLinearExistsPred92 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ absDef_314 g, ∃ τ₁', IsMatrixLinearExistsPred124 σ u N τ₁ τ₁'
def IsSumLePred106 : Prop := ∀ g, (∀ (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℚ) (m : artinGaloisDef_1040 g → ℤ), mvpolyPolyDef_720 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * mvpolyPolyDef_720 τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (artinGaloisDef_872 M : Set (ArtinGaloisNs1088 g → ℂ)) ⊆ artinGaloisDef_872 M' ∧ artin_galois_exists_of_submodule_lem g M' ≤ artin_galois_exists_of_submodule_lem g M
def ArtinGaloisStruct8 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → F.ArtinGaloisNs80 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) 𝒯
def IsMatrixLinearEqZeroPred42 : Prop := ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 → IsMatrixLinearEqPred1004 g M ∧ ∀ (𝔩 : Lie g) τ, ArtinGaloisNs1668 𝔩 τ → ∀ f ∈ artinGaloisDef_872 M, ∀ f' ∈ artinGaloisDef_872 M,
  (∀ x ∈ submoduleAbsDef 𝔩 τ, f x * f' x = 0) → (∀ x ∈ submoduleAbsDef 𝔩 τ, f x = 0) ∨ ∀ x ∈ submoduleAbsDef 𝔩 τ, f' x = 0
theorem matrix_linear_eq_lem_1086 (h : IsMatrixLinearExistsPred50) (h' : IsMatrixLinearEqZeroPred42) : ArtinGaloisStruct436 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def CoreArithmeticNs100 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u →
  (∃ u', SchemesCurvesNs244 σ.symm τ' τ u' ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1 ∧ TensorLiouvilleNs68 N (u N * u' N) 1 ∧
    ∀ x x', IsMatrixLinearExistsPred124 σ u N x x' ↔ IsMatrixLinearExistsPred124 σ.symm u' N x' x) ∧
  ∀ (γ : IsMultiplicativeSpectrumPoint g) τ'' u'', SchemesCurvesNs244 σ (arithmeticAction γ.1 τ) τ'' u'' → ∃ β : IsMultiplicativeSpectrumPoint g, τ'' = arithmeticAction β.1 τ' ∧
    ∀ N, 0 < N → TensorLiouvilleNs68 N (u'' N * γ.1) (β.1 * u N)
def SchemesCurvesNs34 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u (M N : ℕ), SchemesCurvesNs244 σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.CoreArithmeticNs262 (absDef_314 g) (artinGaloisDef_872 M) (IsMatrixLinearExistsPred124 σ u N)
def MatrixStruct112 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def ArtinGaloisNs674 : Prop := ∀ g (𝔩 : Lie g) τ (β : IsMultiplicativeSpectrumPoint g), CoreArithmeticNs236 𝔩 τ → arithmeticAction β.1 '' submoduleAbsDef 𝔩 τ = submoduleAbsDef 𝔩 τ → CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) 𝔩 𝔩 ∧
  (TensorLiouvilleNs68 4 β.1 1 ∨ TensorLiouvilleNs68 4 β.1 (-1) → ∀ z : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → combinatoricsGraphDef_32 β.1 * z = z * combinatoricsGraphDef_32 β.1)
def MatrixStruct26 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def MatrixLinearNs1582 : Prop := ∀ g (u : ℕ → AbelianHeightsNs14 g ℤ), (∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, TensorLiouvilleNs68 N (u N * v) 1) → ∀ U U' : Submodule ℚ (AbelianHeightsNs14 g ℚ), CombinatoricsGraphNs26 u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ h_step_hyp_4496 : Submodule ℚ (AbelianHeightsNs14 g ℚ), CombinatoricsGraphNs26 u U h_step_hyp_4496 → CombinatoricsGraphNs26 u U (U' ⊓ h_step_hyp_4496 : Submodule ℚ (AbelianHeightsNs14 g ℚ))) ∧
    CombinatoricsGraphNs26 u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (AbelianHeightsNs14 g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (AbelianHeightsNs14 g ℚ))
def PolynomialRingsNs1868 : Prop := ∀ g M ρ (x' x : ArtinGaloisNs1088 g) u (𝔩 : Lie g) τ₀ (B : Set (ArtinGaloisNs1088 g)), WittSubspaceNs764 g M → SchemesCurvesNs244 ρ x' x u → ArtinGaloisNs1668 𝔩 τ₀ →
  x' ∈ B → IsMatrixLinearEqZeroPred M B → (∀ τ' ∈ B, ∃ τ ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ₀), IsMatrixLinearExistsPred124 ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ artin_galois_exists_of_submodule_lem g M, x ∈ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ ∧ IsMatrixLinearExistsPred466 ρ u B (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)
def PolynomialRingsNs2338 : Prop := ∀ g M 𝒯 ρ (x' x : ArtinGaloisNs1088 g) u (𝔩 h_step_hyp_27536 : Lie g) (B : Set (ArtinGaloisNs1088 g)), ConvexMeasureCellNs8 g M 𝒯 → SchemesCurvesNs244 ρ x' x u →
  CoreArithmeticNs236 𝔩 x → GeneralPosition (submoduleAbsDef 𝔩 x) x → x' ∈ B → IsMatrixLinearExistsPred466 ρ u B (submoduleAbsDef 𝔩 x) → CoreArithmeticNs236 h_step_hyp_27536 x' → CoreArithmeticNs206 M B h_step_hyp_27536 → CombinatoricsGraphNs26 u h_step_hyp_27536 𝔩
def PolynomialRingsNs2174 : Prop := ∀ g M ρ (y' y : ArtinGaloisNs1088 g) u₀ (𝔩 : Lie g) τ₀, WittSubspaceNs764 g M → IsMatrixLinearExistsPred48 g M → SchemesCurvesNs244 ρ y' y u₀ → CoreArithmeticNs236 𝔩 τ₀ →
  ∃ (h_step_hyp_27536 : Lie g) (x' x : ArtinGaloisNs1088 g) (u : ℕ → AbelianHeightsNs14 g ℤ), CoreArithmeticNs236 h_step_hyp_27536 x' ∧ GeneralPosition (submoduleAbsDef 𝔩 τ₀) x ∧ SchemesCurvesNs244 ρ x' x u ∧ CombinatoricsGraphNs26 u h_step_hyp_27536 𝔩 ∧
    F.IsAbsExistsPred156 (flip (IsMatrixLinearExistsPred124 ρ u₀ (2 * M ^ 2))) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef 𝔩 τ₀)) ⊆ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (submoduleAbsDef h_step_hyp_27536 x')
def ArtinGaloisNs1898 : Prop := ∀ g M σ (τ τ' : ArtinGaloisNs1088 g) u (𝔩 : Lie g), WittSubspaceNs764 g M → IsMatrixLinearExistsPred48 g M → SchemesCurvesNs244 σ τ τ' u → CoreArithmeticNs236 𝔩 τ →
  ∃ h_step_hyp_27536 : Lie g, CoreArithmeticNs236 h_step_hyp_27536 τ' ∧ Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 ∧ finrankDef_12 h_step_hyp_27536 τ' = finrankDef_12 𝔩 τ ∧
    IsMatrixLinearExistsPred466 σ u (submoduleAbsDef 𝔩 τ) (submoduleAbsDef h_step_hyp_27536 τ')
def ArtinGaloisNs714 : Prop := ∀ g M σ (τ τ' : ArtinGaloisNs1088 g) u (𝔩 h_step_hyp_27536 : Lie g), WittSubspaceNs764 g M → IsMatrixLinearExistsPred48 g M → SchemesCurvesNs244 σ τ τ' u → CoreArithmeticNs236 𝔩 τ →
  CoreArithmeticNs236 h_step_hyp_27536 τ' → Module.finrank ℚ h_step_hyp_27536 = Module.finrank ℚ 𝔩 → IsMatrixLinearExistsPred466 σ u (submoduleAbsDef 𝔩 τ) (submoduleAbsDef h_step_hyp_27536 τ') → CombinatoricsGraphNs26 u 𝔩 h_step_hyp_27536 ∧
    ∀ τ₁ ∈ submoduleAbsDef 𝔩 τ, ∃ τ₁' ∈ submoduleAbsDef h_step_hyp_27536 τ', ∃ u₁, SchemesCurvesNs244 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : IsMultiplicativeSpectrumPoint g,
      TensorLiouvilleNs68 4 γ.1 1 ∧ arithmeticAction γ.1 '' submoduleAbsDef h_step_hyp_27536 τ' = submoduleAbsDef h_step_hyp_27536 τ' ∧ TensorLiouvilleNs68 N (u₁ N) (γ.1 * u N)
def CoreArithmeticNs2540 : Prop := ∀ g σ (τ τ' : ArtinGaloisNs1088 g) u, SchemesCurvesNs244 σ τ τ' u → CombinatoricsGraphNs366 τ → CombinatoricsGraphNs366 τ'
def IsMatrixLinearEqPred1794 : Prop := IsMatrixLinearExistsPred50 → WittSubspaceNs26 → ConvexMeasureNs386 → MatrixLinearNs2856 → PolynomialRingsNs1912 → ArtinGaloisNs2432 → IsAbsMemPred16 → IsAbsEqZeroPred16 → CoreArithmeticNs100 → MatrixLinearNs1582 → ArtinGaloisNs1898 → ArtinGaloisNs714 → CoreArithmeticNs2540 → IsFinrankExistsPred106

end MatrixLinearNs2372
