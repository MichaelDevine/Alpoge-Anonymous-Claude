module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

def IsAbelianHeightsNeZeroPred : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs54 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (E : ArtinGaloisNs758)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F) (E₀ : Fin g → 𝓗.E) (f₀ : 𝒞.Φ),
  𝓗.Sized2 s → s ≤ e → ArtinGaloisNs1996 e E w (.inl a₀) (.inl ∘ T) deriv_sum_eq_of_coeff_lem x v → 𝓗.IsWittSubspaceExistsPred6 x → aeval x (𝓗.D E₀) ≠ 0 →
  aeval x (𝒞.W f₀) ≠ 0 → Exceptional (G^[9] e) (x ∘ .inl ∘ T) ∨
    (𝓗.IsWittSubspaceExistsPred6 w ∧ aeval w (𝓗.D E₀) ≠ 0 ∧ aeval w (𝒞.W f₀) ≠ 0 ∧
      ∀ t, WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧ ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0)

def MatrixLinearNs1770 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs54 G → ∀ (s e g : ℕ) (𝒞 : Cone) (𝓗 : WittSubspaceLawsNs2 𝒞 g) (E : ArtinGaloisNs758)
  [DecidableEq E.τ] (F : Type) [Field F] [CharZero F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) (a₀ : 𝒞.θ) (T : E.τ → 𝒞.θ)
  (deriv_sum_eq_of_coeff_lem : E.τ → Derivation ℚ E.K E.K) (x : 𝒞.θ ⊕ 𝒞.η → F) (v : E.τ → 𝒞.θ ⊕ 𝒞.η → F),
  𝓗.Sized2 s → s ≤ e → ArtinGaloisNs1996 e E w (.inl a₀) (.inl ∘ T) deriv_sum_eq_of_coeff_lem x v → Exceptional (G^[9] e) (x ∘ .inl ∘ T) ∨
    ∃ (k : ℕ) (col : Fin k → E.τ × 𝓗.E), IsMatrixLinearNeZeroPred64 (fun c q => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) c q.2) col ∧
      IsMatrixLinearNeZeroPred64 (fun c q => 𝓗.derivDef_2 x a₀ (v q.1) c q.2) col

def AbelianHeightsNs392 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → PolynomialRingsNs54 G → ∀ (e : ℕ) (E : ArtinGaloisNs758) (ι F : Type) [Fintype ι]
  [Field F] [NumberField F] (w : ι → E.K) (x : ι → F), IsEmpty E.τ → E.ConvexMeasureNs1988 e w → Specialises w x →
    logHeight x ≤ G^[9] e * finrank ℚ F

def IsAbelianHeightsLePred54 : Prop := ∀ (s submoduleMatrixSubmoduleDef g n k k₁ : ℕ) (m c e d' X abelianHeightsDef_396 h_step_hyp_42606 hπ hG hD hW : ℝ),
  k ≤ g → g ≤ s → n ≤ s → 8 * (s + 1) ^ 3 ≤ submoduleMatrixSubmoduleDef → 0 ≤ c → 1 ≤ e → d' ≤ s → 0 ≤ X → 0 ≤ abelianHeightsDef_396 →
  2 * hπ + (k * (m - 1) - 1 / (matrix_linear_le_lem_536 g n + 1 : ℝ)) * (e * X) ≤ k * hG + c * d' →
  hD + (g - k) * hW ≤ hπ + (g - k) * (k₁ + 1) * (e * X) + (hπ + e * X + h_step_hyp_42606) / (submoduleMatrixSubmoduleDef + 1) + c →
  hG / e ≤ (m + 1 + 1 / (submoduleMatrixSubmoduleDef + 1 : ℝ)) * X + abelianHeightsDef_396 + c →
  (g + 2 - 1 / (matrix_linear_le_lem_536 g n + 1 : ℝ)) * (e * X) ≤ hD + s * d' →
  (k₁ - 1 / (matrix_linear_le_lem_536 g n + 1 : ℝ)) * (e * X) ≤ hW + s * d' →
  h_step_hyp_42606 ≤ s * (abelianHeightsDef_396 + X + 1) →
    2 * X ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * abelianHeightsDef_396 + 10 * (s + 1) ^ 3 * (c + 1)

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
