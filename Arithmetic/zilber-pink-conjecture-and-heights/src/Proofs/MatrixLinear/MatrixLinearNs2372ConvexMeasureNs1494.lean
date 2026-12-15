import Proofs.MatrixLinear.MatrixLinearNs2372ToC

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def ConvexMeasureNs1494 {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def matrixMatrixDef_80 {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def sumDef_590 (τ : ArtinGaloisNs1088 g) : ℝ := ∑ i, (τ i i).im
def IsAbsExistsPred210 (X Y : Set (ArtinGaloisNs1088 g)) : Set (Set (ArtinGaloisNs1088 g)) :=
  {Z | (∃ γ : IsMultiplicativeSpectrumPoint g, Z = arithmeticAction γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def ArtinGaloisNs46 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), ConvexMeasureNs1494 c Q χ → Q.PosDef ∧ ConvexMeasureNs1494 c' Q⁻¹ fun i => (χ i)⁻¹
def CoreArithmeticNs2740 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), ConvexMeasureNs1494 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def MatrixLinearNs2454 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → ConvexMeasureNs1494 c Q χ → (∀ c', 0 < c' → c' ≤ c → ConvexMeasureNs1494 c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), ConvexMeasureNs1494 c Q' χ' →
    ConvexMeasureNs1494 (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    ConvexMeasureNs1494 c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def PolynomialRingsNs136 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : ArtinGaloisNs1088 g, CombinatoricsGraphNs10 c τ →
  ConvexMeasureNs1494 c' (matrixMatrixDef_250 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(artinGaloisDef_132 τ + witt_subspace_exists_lem_2 (τ.map im)) i j| ≤ 1
def MatrixLinearNs1934 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), ConvexMeasureNs1494 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((matrixMatrixDef_80 A)ᵀ * Q * matrixMatrixDef_80 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (matrixMatrixDef_80 A)ᵀ * Q ∈ Submodule.span ℝ (matrixMatrixDef_80 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def IsMatrixLinearEqPred1100 : Prop := coefficientNorm → ArtinGaloisNs1838 → MatrixLinearNs992 → ArtinGaloisNs46 → MatrixLinearNs2454 → PolynomialRingsNs136 → MatrixLinearNs1934 → IsAbsExistsPred70
def ArtinGaloisNs2390 : Prop := ∀ g (c : ℝ), 0 < c → {γ : IsMultiplicativeSpectrumPoint g | ∃ τ, CombinatoricsGraphNs10 c τ ∧ CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)}.Finite
def PolynomialRingsNs1328 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : IsMultiplicativeSpectrumPoint g, ∀ τ,
    arithmeticAction γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : ArtinGaloisNs1088 g), 0 < c' → c' ≤ c → CombinatoricsGraphNs10 c τ → CombinatoricsGraphNs10 c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : ArtinGaloisNs1088 g | CombinatoricsGraphNs10 c τ ∧ sumDef_590 τ ≤ R}) ∧
  (∀ K ⊆ absDef_314 g, IsCompact K → ∃ (c : ℝ) (G : Finset (IsMultiplicativeSpectrumPoint g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, CombinatoricsGraphNs10 c (arithmeticAction γ.1 τ)) ∧
  ∀ τ ∈ absDef_314 g, ∃ O K : Set (ArtinGaloisNs1088 g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ absDef_314 g ∧ O ∩ absDef_314 g ⊆ K
def IsAbsExistsPred124 : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | SchemesCurvesNs30 (𝔩 : Set (AbelianHeightsNs14 g ℚ)) N ∧ ∃ τ, CombinatoricsGraphNs10 c τ ∧ ArtinGaloisNs1668 𝔩 τ}.Finite
def ArtinGaloisNs3142 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : AbelianHeightsNs14 g ℝ), ArtinGaloisNs1668 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (matrixMatrixDef_250 τ₀)⁻¹ * zᵀ * matrixMatrixDef_250 τ₀ * toR A = toR A * ((matrixMatrixDef_250 τ₀)⁻¹ * zᵀ * matrixMatrixDef_250 τ₀)) ∧
  ∀ τ ∈ submoduleAbsDef 𝔩 τ₀, (matrixMatrixDef_250 τ)⁻¹ * zᵀ * matrixMatrixDef_250 τ = (matrixMatrixDef_250 τ₀)⁻¹ * zᵀ * matrixMatrixDef_250 τ₀
def IsAbsLtPred10 : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → ArtinGaloisNs1668 𝔩 τ₀ → (IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) {τ | CombinatoricsGraphNs10 c τ}).Finite
def IsCompactExistsPred : Prop := ∀ g (𝔩 : Lie g) τ₀, ArtinGaloisNs1668 𝔩 τ₀ →
  (∀ K ⊆ absDef_314 g, IsCompact K → (IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g),
  (∀ τ ∈ absDef_314 g, τ ∈ closure (abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔩 τ₀)) → τ ∈ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔩 τ₀)) ∧
  (∀ h_step_hyp_27536 τ', ArtinGaloisNs1668 h_step_hyp_27536 τ' → submoduleAbsDef h_step_hyp_27536 τ' ⊆ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔩 τ₀) → ∃ γ ∈ Γ, submoduleAbsDef h_step_hyp_27536 τ' ⊆ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)
def IsLinearRecurrenceExistsPred8 : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (ArtinGaloisNs1088 g)), ArtinGaloisNs1668 𝔩 τ₀ → IsOpen O → (O ∩ submoduleAbsDef 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ submoduleAbsDef 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ submoduleAbsDef 𝔩 τ₀, ∀ γ : IsMultiplicativeSpectrumPoint g,
    arithmeticAction γ.1 τ ∈ submoduleAbsDef 𝔩 τ₀ → arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef 𝔩 τ₀

end MatrixLinearNs2372
