import Proofs.ComplexAnalytic.ZLinearRecurrenceNs138
import Proofs.CoreArithmetic.HMatrixLinearNs130
import Proofs.ComplexAnalytic.GCoreArithmeticNs1836

set_option autoImplicit false
noncomputable section
namespace PureShimura.Z
open Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H
open MatrixLinearNs2372.F (AlgebraicNumbers IsMvpolyPolyIdealEqZeroPred2 linear_recurrence_le_lem)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)

def IsComplexAnalyticLtPred2 (P : ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ], (IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ) → Finset (Finset κ) → ℕ → Prop) : Prop :=
  ∀ (D : PolynomialRingsNs280) (κ : Type) [Fintype κ] θ 𝒯 k, D.Base 3 θ 𝒯 → (∀ i, D.ArtinGaloisNs1316 3 k fun y => θ y i) → P D κ θ 𝒯 k
def IsCoreArithmeticLtPred76 : Prop := ∀ (D : PolynomialRingsNs280) (a : D.MatrixLinearNs1498), ∃ C : ℝ, ∀ y ∈ D.X, ∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → arithmeticAction γ y ∈ a.set →
  ‖arithmeticAction γ y‖ ≤ C * (1 + ‖y‖)
def IsMatrixLinearLePred112 : Prop := ∀ (D : PolynomialRingsNs280) (M : ℕ) (ι : Type) [Fintype ι] (k : ι → ℕ) (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (a : D.MatrixLinearNs1498), 0 < M →
  (∀ i, D.ArtinGaloisNs1316 M (k i) (f i)) → (∀ y ∈ D.X, ∃ i, f i y ≠ 0) → ∃ C : ℝ, ∀ y ∈ a.set, Real.exp (-(C * (1 + ‖y‖))) ≤ ∑ i, ‖f i y‖
def IsComplexAnalyticEqPred290 : Prop := IsMatrixLinearLePred112 → IsCoreArithmeticLtPred76 → IsExpNormExistsPred26
def IsComplexAnalyticEqPred52 : Prop := F.CanonicalHeights → IsCoreArithmeticExistsPred310 → IsCoreArithmeticLtPred76 → IsExpNormExistsPred26 → IsIdealTotDegLtPred
def complexAnalyticDef_122 : Prop := ∀ D : PolynomialRingsNs280, ∃ (e : ℕ) (u : D.core_arithmetic_eq_of_matrix_lem_476 3 → ℝ), Summable u ∧
  ∀ y ∈ D.X, ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 3, matrixMatrixDef_4 D (arithmeticAction γ.1 y) ^ e ≤ (1 + ‖y‖) ^ e * u γ
def IsComplexAnalyticExistsPred62 : Prop := ∀ (D : PolynomialRingsNs280) U y₁, D.ArtinGaloisNs1668 U y₁ → ∀ y ∈ D.submoduleAbsDef U y₁, ∃ t, CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧
  ∀ x ∈ D.submoduleAbsDef U y₁, t *ᵥ x ∈ D.submoduleAbsDef U y₁
def IsMvpolyPolyDetMemPred : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) t, CoreArithmeticNs1730 D t → ∀ v ∈ c.Ω, AnalyticAt ℂ (fun v => c.cd (t *ᵥ c.pt v)) v ∧
  (fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) v).det * D.detDef_26 (t.map ofReal) (c.pt v) = 1
def polynomial_rings_eq_lem_4394 {D : PolynomialRingsNs280} (c : ComplexAnalyticNs30 D) {s i ρ ρ' : ℕ} (g : Fin ρ → CoreArithmeticNs1920 D.n ℂ) (P : Fin ρ' → MvPolynomial (Fin c.N) ℂ)
    (σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ') (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) (μ : MatrixLinearNs36 s i) : LinearRecurrenceNs138 s → ℂ :=
  Sum.elim (fun a w => D.detDef_26 (g a) (c.pt (z w))) (fun b w => eval (z w) (P b)) (σ μ)
def IsValExistsPred50 : Prop := ∀ (D : PolynomialRingsNs280) (c : ComplexAnalyticNs30 D) U y₁, D.ArtinGaloisNs1668 U y₁ → ∃ (ρ : ℕ) (g : Fin ρ → CoreArithmeticNs1920 D.n ℂ),
  (∀ b : Fin ρ → ℂ, (∀ x ∈ D.submoduleAbsDef U y₁, ∑ a, b a * D.detDef_26 (g a) x = 0) → b = 0) ∧ ∀ s i ρ' (σ : MatrixLinearNs36 s i ≃ Fin ρ ⊕ Fin ρ') P,
    ∃ (C : ℝ) (e : ℕ), ∀ y ∈ D.submoduleAbsDef U y₁, ∃ t, CoreArithmeticNs1730 D t ∧ t * t = 1 ∧ t *ᵥ y₁ = y ∧ ∀ z w A (x : ℝ), AnalyticAt ℂ z w →
      AnalyticAt ℂ A w → z w = c.cd y → (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleAbsDef U y₁) → 1 ≤ x →
      (∀ j, MatrixLinearNs84 A i (fun w' => c.cd (t *ᵥ c.pt (z w')) j - c.cd y₁ j) w x) →
        ‖deriv_dvd_lem A (polynomial_rings_eq_lem_4394 c g P σ z) w‖ ^ 2 ≤ C * matrixMatrixDef_4 D y * x ^ e
def complexAnalyticDef_18 : Prop := IsComplexAnalyticLtPred2 fun D _ _ θ 𝒯 k => ∀ c : ℕ, ∃ C : ℝ, ∀ y ∈ D.X, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
  normSumProdDef D θ 𝒯 y * ((1 + ‖arithmeticAction γ y‖) * (1 + ‖θ y‖ ^ 2 * matrixMatrixDef_4 D y ^ k)) ^ c ≤ C
def complexAnalyticDef_108 : Prop := IsComplexAnalyticLtPred2 fun D κ _ θ 𝒯 _ => ∀ (c : ComplexAnalyticNs30 D), ∀ v₁ ∈ c.Ω, ∃ (ε : ℝ) (e : ℕ), 0 < ε ∧ ∀ t r, CoreArithmeticNs1730 D t →
  r = ε * normSumProdDef D θ 𝒯 (t *ᵥ c.pt v₁) ^ e → ∃ (i₀ : κ) (I : Fin c.N → κ), r ≤ 1 ∧ (∀ i, ‖linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v₁) i‖ ≤ 1) ∧
    AnalyticOnNhd ℂ (fun v => linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₁ r) ∧ (∀ v ∈ ball v₁ r, ‖linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
    r ≤ ‖(fderiv ℂ (fun v => linear_recurrence_le_lem θ i₀ (t *ᵥ c.pt v) ∘ I) v₁).det‖
def IsComplexAnalyticEqPred252 : Prop := IsComplexAnalyticLtPred2 fun D κ _ θ 𝒯 _ => ∀ (c : ComplexAnalyticNs30 D), ∀ v₁ ∈ c.Ω, ∀ i m : ℕ, ∃ (q e : ℕ) (C : ℝ), 0 < q ∧ ∀ t, CoreArithmeticNs1730 D t →
  ∃ (α : CoreArithmeticNs1920 D.n ℚ) (i₀ : κ), MatrixLinearNs2350 D q α ∧ (∀ j, ‖linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
    ∀ s (A : LinearRecurrenceNs138 s → Fin s → LinearRecurrenceNs138 s) (v : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
      (∀ j, MatrixLinearNs84 A i (fun w' => linear_recurrence_le_lem θ i₀ (matrix_linear_eq_lem_120 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
        (∀ j, MatrixLinearNs84 A i (fun w' => v w' j - v₁ j) w x') ∧ normSumProdDef D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ C * x ^ e
def CoreArithmeticNs2176 : Prop := IsZetaLseriesLtPred2 fun D _ κ _ θ => ∀ (c : ComplexAnalyticNs30 D) c₀, ∀ v ∈ c.Ω, θ (c.pt v) c₀ ≠ 0 → ∃ ψ : (κ → ℂ) → Fin c.N → ℂ,
  AnalyticAt ℂ ψ (linear_recurrence_le_lem θ c₀ (c.pt v)) ∧ (∀ᶠ v' in 𝓝 v, ψ (linear_recurrence_le_lem θ c₀ (c.pt v')) = v') ∧
    ∀ᶠ u in 𝓝 (linear_recurrence_le_lem θ c₀ (c.pt v)), (∃ x ∈ D.X, θ x c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ x = u) → linear_recurrence_le_lem θ c₀ (c.pt (ψ u)) = u
def IsSumEventuallyPred4 : Prop := IsZetaLseriesLtPred2 fun D _ κ _ θ => ∀ (c : ComplexAnalyticNs30 D) s (η : κ → ℂ) (I : Fin s → κ) (z : LinearRecurrenceNs138 s → LinearRecurrenceNs138 c.N) c₁, ∀ p ∈ D.X, PolynomialRingsNs852 η I →
  AnalyticAt ℂ z (η ∘ I) → z (η ∘ I) = c.cd p → θ p c₁ ≠ 0 → CoreArithmeticStepNs2 η I (fun w => linear_recurrence_le_lem θ c₁ (c.pt (z w))) (η ∘ I) →
  ∃ U, D.ArtinGaloisNs1668 U p ∧ (∀ᶠ w in 𝓝 (η ∘ I), c.pt (z w) ∈ D.submoduleAbsDef U p) ∧ ∀ (ρ : ℕ) (g : Fin ρ → CoreArithmeticNs1920 D.n ℂ) (b : Fin ρ → ℂ),
    (∀ᶠ w in 𝓝 (η ∘ I), ∑ a, b a * D.detDef_26 (g a) (c.pt (z w)) = 0) → ∀ x ∈ D.submoduleAbsDef U p, ∑ a, b a * D.detDef_26 (g a) x = 0
section
variable {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (M : ℕ) {a : ℕ} (𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ)
def IsConvexMeasureLePred (c₀ : Fin (C.r M)) (x : IsPolynomialRingsEqPred490 D.n ℝ) : Fin (C.r M) ⊕ Fin a × Fin (C.r 3) × Fin (C.r 3) → ℂ :=
  Sum.elim (linear_recurrence_le_lem (C.θ M) c₀ x) fun j => linear_recurrence_le_lem (C.θ 3) j.2.1 (matrix_linear_eq_lem_120 D (𝒜 j.1) x) j.2.2
def ConvexMeasureCellNs8 : Prop := 0 < M ∧ (∃ q, 3 * q ^ 2 ∣ M ∧ ∀ i, MatrixLinearNs2350 D q (𝒜 i) ∧ MatrixLinearNs2350 D q (𝒜 i)⁻¹) ∧
  ∀ i, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, 𝒜 i * submoduleDef_162 γ = submoduleDef_162 δ * 𝒜 i
end
def PolySeparableInjStruct : Prop := ∀ (D : PolynomialRingsNs280) q, 0 < q → ∃ (a M₀ : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ), 0 < M₀ ∧ 𝒜 0 = 1 ∧
  (∀ M, 0 < M → M₀ ∣ M → ConvexMeasureCellNs8 M 𝒜) ∧ ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i
def CoreArithmeticNs4000 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M a (𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ) (σ : ℂ ≃+* ℂ) x x' u, ConvexMeasureCellNs8 M 𝒜 → σ (C.ζ 3) = C.ζ 3 →
  σ (C.ζ M) = C.ζ M → C.SchemesCurvesNs244 σ x x' u → MatrixLinearNs774 M (u M) 1 → ∀ c₀ j, σ (IsConvexMeasureLePred C M 𝒜 c₀ x j) = IsConvexMeasureLePred C M 𝒜 c₀ x' j
def CoreArithmeticNs2850 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M a (𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ) c₀, ConvexMeasureCellNs8 M 𝒜 → ∀ p ∈ D.X, C.θ M p c₀ ≠ 0 →
  (∀ y ∈ IsArtinGaloisLtPred22 (IsConvexMeasureLePred C M 𝒜 c₀ p), (∃ T ∈ C.𝒯 M, ∏ i ∈ T, y (.inl i) ≠ 0) → ∃ x ∈ D.X, C.θ M x c₀ ≠ 0 ∧ IsConvexMeasureLePred C M 𝒜 c₀ x = y) ∧
    ∀ c₁ j, C.θ 3 p c₁ ≠ 0 → IsAlgebraic (Algebra.adjoin ℚ (Set.range (linear_recurrence_le_lem (C.θ 3) c₁ p))) (IsConvexMeasureLePred C M 𝒜 c₀ p j)
def IsPrimeValLtPred : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M, 0 < M → 3 ∣ M → ∃ N : ℕ, 0 < N ∧ ∀ x ∈ D.X, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3,
  ∀ (O : ValuationSubring ℂ) c₀, O.valuation (N : ℂ) = 1 → ¬ ArtinGaloisNs2700 C x O → C.θ M x c₀ ≠ 0 → C.θ M (arithmeticAction γ x) c₀ ≠ 0 →
    (∀ b, linear_recurrence_le_lem (C.θ M) c₀ x b ∈ O ∧ O.valuation (linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction γ x) b - linear_recurrence_le_lem (C.θ M) c₀ x b) < 1) → γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M
def IsPolyValExistsPred2 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6) M a (𝒜 : Fin a → CoreArithmeticNs1920 D.n ℚ), ConvexMeasureCellNs8 M 𝒜 → ∃ c : ℕ,
  ∀ y (k : AlgClosureLoc10) [NumberField k] (R : ℝ), C.ArtinGaloisNs846 k y → CombinatoricsGraphNs72 C k y R → ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (C.θ 3 y) (C.θ 3 x) → ∀ c₀,
    ∃ (k' : AlgClosureLoc10) (_ : NumberField k'), (∀ j, IsConvexMeasureLePred C M 𝒜 c₀ x j ∈ k') ∧
      OptimalSubvarieties.MatrixLinearNs1842.discrFinrankLogDef_6 k' + Module.finrank ℚ k' ≤ (Module.finrank ℚ k + 2) ^ c * (R + 1)
def IsNormExistsPred52 : Prop := ∀ (D : PolynomialRingsNs280) (C : D.LinearRecurrenceNs6), ∀ p ∈ D.X, ∀ c₁, C.θ 3 p c₁ ≠ 0 →
  ∃ (M a s : ℕ) (𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ) (c₀ : Fin (C.r M)) (I : Fin s → Fin (C.r 3)), 𝒜 0 = 1 ∧ ConvexMeasureCellNs8 M 𝒜 ∧
    C.θ M p c₀ ≠ 0 ∧ PolynomialRingsNs852 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) ∧
    IsMvpolyPolyDetExistsPred4 (IsConvexMeasureLePred C M 𝒜 c₀ p) (fun b => .inr (0, c₁, I b)) fun c => .inr (0, c₁, c)
def IsComplexAnalyticEqPred28 : Prop := IsDerivInjExistsPred → IsMatrixLinearExistsPred20 → IsMatrixEventuallyPred2 → ComplexAnalyticNs6.IsDiffExistsPred10 → ComplexAnalyticNs6.ArtinGaloisStruct8 → CombinatoricsGraphNs1064.IsDiffAbsExistsPred → CombinatoricsGraphNs1064.IsTensorLiouvilleIffPred8 → F.CanonicalHeights → OptimalSubvarieties.MatrixLinearNs1428.DiffOnDiffAnalyticStruct → complexAnalyticDef_122 → IsMvpolyPolyDetMemPred → IsValExistsPred50 → complexAnalyticDef_18 → IsComplexAnalyticEqPred252 →
  CoreArithmeticNs2176 → IsSumEventuallyPred4 → PolySeparableInjStruct → CoreArithmeticNs2850 → IsNormExistsPred52
def IsComplexAnalyticEqPred6 : Prop := OptimalSubvarieties.CombinatoricsGraphNs804 → OptimalSubvarieties.MatrixLinearNs1842.CardStruct → MatrixLinearNs2372.ComplexAnalyticNs108.PolynomialRingsStruct336 → MatrixLinearNs790.PolynomialRingsNs2176 → IsComplexAnalyticEventuallyPred10 → IsNormExistsPred52 → CoreArithmeticNs2850 → IsPolyValExistsPred2 → ∀ S, IsLogHeightDiscrFinrankExistsPred30 S

end PureShimura.Z
