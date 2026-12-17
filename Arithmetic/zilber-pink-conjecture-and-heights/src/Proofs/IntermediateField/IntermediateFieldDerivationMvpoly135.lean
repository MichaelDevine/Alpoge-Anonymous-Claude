import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly63

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.N
open MvPolynomial aux_sym_9078.aux_sym_3096
variable {σ L : Type} [Field L] [CharZero L] (T : σ → L)

def auxDef_12272 (𝔪 : Ideal (aux_decl_700 T)) (O : ValuationSubring L) : Prop := (∃ π, Prime π ∧ Over (aux_sym_1037 T) π O) ∧
  ∀ a : aux_decl_700 T, O.valuation a < 1 → a ∈ 𝔪
def aux_sym_9593 (𝔪 : Ideal (aux_decl_700 T)) (f : L) : Prop := ∃ a : aux_decl_700 T, a ∉ 𝔪 ∧ (a : L) ∈ IntermediateField.adjoin (AuxNs187 T) {f} ∧ a * f ∈ aux_decl_700 T
def aux_sym_3254 (O : ValuationSubring L) (K : IntermediateField (AuxNs187 T) L) : Prop := ∀ ι : K →ₐ[AuxNs187 T] L,
  (∀ b : K, (b : L) ∈ aux_decl_700 T → O.valuation (ι b - b) < 1) → ∀ b, ι b = b
def AuxNs366 (P : ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L], (σ → L) → Prop) : Prop :=
  ∀ (σ L : Type) [Fintype σ] [Nonempty σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L), IsTranscendenceBasis ℚ T → P σ L T

def idealDef_19 : Prop := AuxNs366 fun _ _ _ _ _ T => ∀ (𝔪 : Ideal (aux_decl_700 T)) f, 𝔪.IsPrime → (∀ O, auxDef_12272 T 𝔪 O → f ∈ O) → aux_sym_9593 T 𝔪 f
def auxDef_13631 : Prop := AuxNs366 fun _ L _ _ _ T => ∀ (O : ValuationSubring L) π (K : IntermediateField (AuxNs187 T) L) [FiniteDimensional (AuxNs187 T) K]
  (δ : Derivation ℤ L L), Prime π → Over (aux_sym_1037 T) π O → aux_sym_3254 T O K → (∀ i, δ (T i) ∈ O) → ∀ b ∈ K, b ∈ O → δ b ∈ O
def intermediateFieldMvpolyPolyDef_2 : Prop := AuxNs366 fun σ L _ _ _ T => ∀ (𝔪 : Ideal (aux_decl_700 T)) (K : IntermediateField (AuxNs187 T) L) [FiniteDimensional (AuxNs187 T) K]
  (ι ι' : K →ₐ[AuxNs187 T] L) (η : K) (Q : Polynomial (MvPolynomial σ ℤ)) (ν : σ →₀ ℕ), 𝔪.IsPrime →
  (∀ O, auxDef_12272 T 𝔪 O → aux_sym_3254 T O ι.fieldRange ∧ aux_sym_3254 T O ι'.fieldRange) → (η : L) ∈ aux_decl_700 T → Q.eval₂ (aux_sym_1037 T) (ι η - ι' η) = 0 →
  ν.degree = (Q.coeff 0).totalDegree → (((∏ i, (ν i).factorial : ℕ) * (Q.coeff 0).coeff ν : ℤ) : aux_decl_700 T) ∉ 𝔪 →
    ∃ (b : K) (c : aux_decl_700 T), (b : L) ∈ aux_decl_700 T ∧ (c : L) = ι b - ι' b ∧ c ∉ 𝔪
def auxDef_9151 : Prop := AuxNs366 fun σ L _ _ _ T => ∀ (i₀ : σ) (E : ℕ) (O : ValuationSubring L) (s : Finset L) (ι : L ≃+* L), 0 < E →
  Over (aux_sym_1037 T) (X i₀) O → (∀ i, ι (T i) = T i) → (∀ b ∈ aux_decl_700 T, O.valuation (ι b - b) < 1) → ∃ κ : L ≃+* L,
    κ (T i₀ ^ E) = T i₀ ^ E ∧ (∀ i, i ≠ i₀ → κ (T i) = T i) ∧ (∀ b ∈ aux_decl_700 T, O.valuation (κ b - b) < 1) ∧ ∀ b ∈ s, ι b = (κ ^ E) b
def auxDef_14276 : Prop := AuxNs366 fun σ L _ _ _ T => ∀ (i₀ : σ) (𝔪 : Ideal (aux_decl_700 T)) (φ : L) (A : ℕ), 𝔪.IsPrime → φ ≠ 0 →
  ((A.factorial : ℕ) : aux_decl_700 T) ∉ 𝔪 → (∀ O, auxDef_12272 T 𝔪 O → aux_sym_3254 T O (IntermediateField.adjoin (AuxNs187 T) {φ})) → aux_sym_9593 T 𝔪 φ →
  aux_sym_9593 T 𝔪 (T i₀ ^ A / φ) → ∃ a ≤ A, aux_sym_9593 T 𝔪 (φ / T i₀ ^ a) ∧ aux_sym_9593 T 𝔪 (T i₀ ^ a / φ)
def finsetDef_159 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : Fin n → K) (Φ : Finset (aux_decl_700 x)),
  IsTranscendenceBasis ℚ x → 0 ∉ Φ → ∃ (Ψ : Finset (aux_decl_700 x)) (𝒯 : Finset (Fin n → aux_decl_700 x)) (N e : ℕ), 0 ∉ Ψ ∧ Φ ⊆ Ψ ∧ 0 < N ∧ 0 < e ∧
  (∀ t ∈ 𝒯, IsTranscendenceBasis ℚ (fun i => (t i : K)) ∧ (∀ i, t i ∈ Ψ) ∧ ∀ ψ ∈ Ψ, (N * ψ : K) ∈ aux_decl_700 fun i => (t i : K)) ∧
  ∀ (W : ValuationSubring ℂ) (p : aux_decl_700 x →+* W) (ϖ : W) (a : aux_decl_700 x → ℕ) (A E : ℕ), 0 < E → ϖ ≠ 0 → W.valuation ϖ < 1 →
    (∀ ψ ∈ Ψ, a ψ ≤ A ∧ W.valuation (p ψ) = W.valuation ϖ ^ (e * E * a ψ)) → IsUnit ((N * (e * E * A).factorial : ℕ) : W) →
    ∃ t ∈ 𝒯, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (T : Option (Fin n) → L) (j : K →+* L) (q : aux_decl_700 T →+* W),
      IsTranscendenceBasis ℚ T → (∀ i, j (t i) = T none ^ (e * E * a (t i)) * T (some i)) → (∀ h, q ⟨T none, h⟩ = ϖ) →
      (∀ (b : aux_decl_700 x) h, q ⟨j b, h⟩ = p b) → let 𝔪 := (IsLocalRing.maximalIdeal W).comap q
      ∀ φ ∈ Φ, aux_sym_9593 T 𝔪 (j φ / T none ^ (e * E * a φ)) ∧ aux_sym_9593 T 𝔪 (T none ^ (e * E * a φ) / j φ) ∧
        ∀ O, auxDef_12272 T 𝔪 O → aux_sym_3254 T O (IntermediateField.adjoin (AuxNs187 T) {j φ})

def aux_sym_1601 (k : IntermediateField ℚ ℂ) (S : Set ℂ) (B : ℝ) : Prop := ∃ d : ℕ, 0 < d ∧ d ≤ B ∧
  ∀ a ∈ S, a ∈ k ∧ IsIntegral ℤ (d * a) ∧ ∀ τ : ℂ ≃+* ℂ, ‖τ a‖ ≤ B
def aux_sym_5969 {n : ℕ} (φ : Fin n → MvPowerSeries (Fin n) ℂ) (M : ℕ) : Set ℂ :=
  {a | ∃ i ν, ν.degree ≤ M ∧ a = MvPowerSeries.coeff ν (φ i)}
def aux_sym_556 : Prop := ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (φ z : Fin n → MvPowerSeries (Fin n) ℂ)
  (Λ : Fin n → ℂ) (c₀ : ℕ), (∀ M, aux_sym_1601 k (aux_sym_5969 φ M) (2 ^ (M + 2) ^ c₀)) → (∀ i, (φ i).constantCoeff = 0) →
  (∀ i, 2 ≤ (z i - MvPowerSeries.X i).order) → (∀ i, (z i).subst φ = Λ i • z i) →
  (∀ i (ν : Fin n →₀ ℕ), 2 ≤ ν.degree → ν.prod (fun j m => Λ j ^ m) ≠ Λ i) → ∃ c : ℕ,
    ∀ (ψ : Fin n → MvPowerSeries (Fin n) ℂ) (μ : Fin n → ℂ) (H M : ℕ), aux_sym_1601 k (Set.range μ) (2 ^ H) →
      (∀ i, (ψ i).constantCoeff = 0) → (∀ i, (z i).subst ψ = μ i • z i) → aux_sym_1601 k (aux_sym_5969 ψ M) (2 ^ (M + H + 2) ^ c)
def complexDef_537 : Prop := ∀ (n : ℕ) (φ : Fin n → MvPowerSeries (Fin n) ℂ) (k₀ : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k₀],
  (∀ i, ∃ P : Polynomial (MvPolynomial (Fin n) k₀), P ≠ 0 ∧
    P.eval₂ (aeval (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) ℂ)).toRingHom (φ i) = 0) →
  ∃ (k : IntermediateField ℚ ℂ) (c : ℕ), FiniteDimensional ℚ k ∧ ∀ M, aux_sym_1601 k (aux_sym_5969 φ M) (2 ^ (M + 2) ^ c)
end aux_sym_6671.N
