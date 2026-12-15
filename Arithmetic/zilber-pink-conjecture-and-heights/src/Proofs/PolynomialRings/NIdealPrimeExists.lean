import Proofs.PolynomialRings.CurveReductionMatrixLinearNs1270

set_option autoImplicit false
noncomputable section
namespace PureShimura.N
open MvPolynomial MatrixLinearNs2372.CurveReduction
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def IsIdealPrimeValExistsPred2 (𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (mvpolyPolyDef_146 T) π O) ∧
  ∀ a : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, O.valuation a < 1 → a ∈ 𝔪
def PolynomialRingsNs2010 (𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)) (f : L) : Prop := ∃ a : polynomial_rings_mem_of_mvpoly_poly_lem_112 T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (CoreArithmeticNs98 T) {f} ∧ a * f ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T
def CoreArithmeticNs1252 (O : ValuationSubring L) (K : IntermediateField (CoreArithmeticNs98 T) L) : Prop := ∀ ι : K →ₐ[CoreArithmeticNs98 T] L,
  (∀ b : K, (b : L) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def CoreArithmeticNs186 (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def IsIdealPrimeMemPred : Prop := CoreArithmeticNs186 fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)) f, 𝔪.IsPrime → (∀ O, IsIdealPrimeValExistsPred2 T 𝔪 O → f ∈ O) → PolynomialRingsNs2010 T 𝔪 f
def IsAnalyticDerivExistsPred : Prop := CoreArithmeticNs186 fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (CoreArithmeticNs98 T) L) [FiniteDimensional (CoreArithmeticNs98 T) K]
  (δ : Derivation ℤ L L), Prime π → Over (mvpolyPolyDef_146 T) π O → CoreArithmeticNs1252 T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def IsMvpolyPolyIdealExistsPred46 : Prop := CoreArithmeticNs186 fun σ L _ _ _ T => ∀ (𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)) (K : IntermediateField (CoreArithmeticNs98 T) L) [FiniteDimensional (CoreArithmeticNs98 T) K]
  (ι ι' : K →ₐ[CoreArithmeticNs98 T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, IsIdealPrimeValExistsPred2 T 𝔪 O → CoreArithmeticNs1252 T O ι.fieldRange ∧ CoreArithmeticNs1252 T O ι'.fieldRange) → (η : L) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T → Q.eval₂ (mvpolyPolyDef_146 T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∉ 𝔪 →
    ∃ (b : K) (c : polynomial_rings_mem_of_mvpoly_poly_lem_112 T), (b : L) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def IsValProdExistsPred2 : Prop := CoreArithmeticNs186 fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (mvpolyPolyDef_146 T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def IsIdealPrimeExistsPred32 : Prop := CoreArithmeticNs186 fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (polynomial_rings_mem_of_mvpoly_poly_lem_112 T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : polynomial_rings_mem_of_mvpoly_poly_lem_112 T) ∉ 𝔪 → (∀ O, IsIdealPrimeValExistsPred2 T 𝔪 O → CoreArithmeticNs1252 T O (IntermediateField.adjoin (CoreArithmeticNs98 T) {φ})) → PolynomialRingsNs2010 T 𝔪 φ →
  PolynomialRingsNs2010 T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, PolynomialRingsNs2010 T 𝔪 (φ / T i₀ ^ a) ∧ PolynomialRingsNs2010 T 𝔪 (T i₀ ^ a / φ)
def IsCardExistsPred54 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (polynomial_rings_mem_of_mvpoly_poly_lem_112 x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (polynomial_rings_mem_of_mvpoly_poly_lem_112 x)) (𝒯 : Finset (Fin n → polynomial_rings_mem_of_mvpoly_poly_lem_112 x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ polynomial_rings_mem_of_mvpoly_poly_lem_112 fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : polynomial_rings_mem_of_mvpoly_poly_lem_112 x →+* W) (ϖ : W) (a : polynomial_rings_mem_of_mvpoly_poly_lem_112 x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : polynomial_rings_mem_of_mvpoly_poly_lem_112 T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : polynomial_rings_mem_of_mvpoly_poly_lem_112 x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, PolynomialRingsNs2010 T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ PolynomialRingsNs2010 T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, IsIdealPrimeValExistsPred2 T 𝔪 O → CoreArithmeticNs1252 T O (IntermediateField.adjoin (CoreArithmeticNs98 T) {j φ})

def MatrixLinearNs466 (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def IsAbsExistsPred204 {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def SumStruct4 : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, MatrixLinearNs466 k (IsAbsExistsPred204 φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), MatrixLinearNs466 k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → MatrixLinearNs466 k (IsAbsExistsPred204 ψ M) (2 ^ (M + H + 2) ^ c)
def IsCardNormExistsPred6 : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, MatrixLinearNs466 k (IsAbsExistsPred204 φ M) (2 ^ (M + 2) ^ c)
end PureShimura.N
