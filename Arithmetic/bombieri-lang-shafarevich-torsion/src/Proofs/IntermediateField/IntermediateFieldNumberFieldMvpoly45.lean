module
public import Proofs.WittVector.WittIntermediateFieldNumberField5
public import Proofs.WittVector.WittMvpolyPoly38

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module

def numberFieldFinrankAevalDef (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.AuxNs597 N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) →
    logHeight (fun f => aeval (𝒞.aux_sym_1161 t y) (𝒞.W f)) / finrank ℚ L' ≤
      𝒞.k₁ * logHeight t / finrank ℚ L + F N

def intermediateFieldNumberFieldFinrankDef_8 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N d : ℕ), 𝒞.AuxNs597 N → d ≤ N → ∀ (L L' : Type) [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'], finrank ℚ L' ≤ d → ∀ (t : 𝒞.θ → L) (y : 𝒞.η → L'),
      IntermediateField.adjoin L (Set.range y) = ⊤ →
      (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) →
      Real.log |(discr L' : ℝ)| ≤
        finrank L L' * Real.log |(discr L : ℝ)| + F N * (logHeight t + finrank ℚ L)

def numberFieldFinrankRingHomDef_22 (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 → ∀ H : ℝ,
      F N * (logHeight t + Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        ∀ φ : L →+* ℂ, ∃ a, H - F N ≤ Real.log ‖φ (s * t a)‖ ∧
          ∀ a', Real.log ‖φ (s * t a')‖ ≤ H + F N

def numberFieldFinrankLogDef_6 (F : ℕ → ℕ) : Prop :=
  ∀ (N d : ℕ) (ι : Type) [Fintype ι], d ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ t : ι → L, t ≠ 0 →
    ∀ S : Finset Nat.Primes,
      ∃ s : L, s ≠ 0 ∧ (∀ a, IsIntegral ℤ (s * t a)) ∧
        (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
          ∃ a, w.valuation L (s * t a) = 1) ∧
        logHeight ![(1 : L), s] ≤ F N * (∑ a, logHeight ![(1 : L), t a] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def numberFieldFinrankLogDef_101 (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ (ω : ι → L) (S : Finset Nat.Primes), ω ≠ 0 → (∀ f, IsIntegral ℤ (ω f)) →
      (∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        ∃ f, w.valuation L (ω f) = 1) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ f, ∀ q ∈ S, ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L),
          ((q : ℕ) : 𝓞 L) ∈ w.asIdeal → w.valuation L (A f) ≤ 1) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def intermediateFieldNumberFieldFinrankDef_23 (c₀ F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → 0 < c₀ N ∧ ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ S : Finset Nat.Primes, ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) (c₀ N)) ∧
      logHeight ![(1 : L), (θ : L)] ≤ F N * (Real.log |(discr L : ℝ)| +
        finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1))

def intermediateFieldNumberFieldFinrankDef_6 (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ H : ℝ, F N * (Real.log |(discr L : ℝ)| + 1) ≤ H →
      ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
        (∀ φ : L →+* ℂ, Real.log ‖φ θ‖ ≤ H + F N) ∧
        (∀ φ ψ : L →+* ℂ, φ ≠ ψ → H - F N ≤ Real.log ‖φ θ - ψ θ‖) ∧
        logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * (H + F N)

def numberFieldFinrankRingHomDef_51 (F : ℕ → ℕ) : Prop :=
  ∀ (N d g : ℕ) (ι : Type) [Fintype ι], d ≤ N → g ≤ N → Fintype.card ι ≤ N →
    ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ (ω : ι → L) (B : ℝ),
      (∀ φ : L →+* ℂ, ∃ f, Real.exp (-B) ≤ ‖φ (ω f)‖) →
      (∀ (φ : L →+* ℂ) f, ‖φ (ω f)‖ ≤ Real.exp B) →
      ∃ A : ι → L, ∑ f, A f * ω f ^ g = 1 ∧
        (∀ (φ : L →+* ℂ) f, ‖φ (A f)‖ ≤ Real.exp (F N * (B + 1))) ∧
        ∀ f, logHeight ![(1 : L), A f] ≤ F N * (∑ f', logHeight ![(1 : L), ω f'] +
          Real.log |(discr L : ℝ)| + finrank ℚ L * (B + 1))

def numberFieldRingHomAlgHomDef_10 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (N : ℕ), 𝒞.AuxNs597 N → ∀ (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (t : 𝒞.θ → L) (y : 𝒞.η → L'),
    (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 t y) G = 0) →
    (∀ s : L, (∀ a, IsIntegral ℤ (s * t a)) →
      ∀ j, IsIntegral ℤ (algebraMap L L' s ^ 𝒞.wt j * y j)) ∧
    ∀ (φ : L' →+* ℂ) j, ‖φ (y j)‖ ≤
      Real.exp (F N) * (⨆ a, ‖φ (algebraMap L L' (t a))‖) ^ 𝒞.wt j

def intermediateFieldNumberFieldFinrankDef_35 (F : ℕ → ℕ) : Prop :=
  ∀ (N d C₁ : ℕ), d ≤ N → C₁ ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    (∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ → (∀ φ : L →+* ℂ, ‖φ θ‖ ≤ Real.exp C₁) →
      (∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-(C₁ : ℝ)) ≤ ‖φ θ - ψ θ‖) →
      ∀ (α : L) (B : ℝ), (∀ φ : L →+* ℂ, ‖φ α‖ ≤ Real.exp B) →
        ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
          ∀ k, |(c k : ℝ)| ≤ Real.exp (B + F N)) ∧
    ∀ (θ : 𝓞 L), IntermediateField.adjoin ℚ {(θ : L)} = ⊤ → ∀ (q : Nat.Primes) (α : L),
      (∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 L), ((q : ℕ) : 𝓞 L) ∈ w.asIdeal →
        w.valuation L α ≤ 1) →
      ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * (θ : L) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k)

def intermediateFieldNumberFieldFinrankDef_27 (F : ℕ → ℕ) : Prop :=
  ∀ N d : ℕ, d ≤ N → ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d →
    ∀ θ : L, IntermediateField.adjoin ℚ {θ} = ⊤ →
      (∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ F N * (logHeight ![(1 : L), θ] + 1)) ∧
      ∀ α : L, ∃ c : Fin (finrank ℚ L) → ℚ, α = ∑ k, (c k : L) * θ ^ (k : ℕ) ∧
        ∀ k, logHeight ![(1 : ℚ), c k] ≤
          F N * (logHeight ![(1 : L), θ] + logHeight ![(1 : L), α] + 1)

def numberFieldMatrixFinrankDef_9 (F : ℕ → ℕ) : Prop :=
  ∀ (𝒞 : Cone) (g M N : ℕ), 𝒞.AuxNs431 g M → 𝒞.AuxNs597 N →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → (∃ f, auxDef_8630 M τ f ≠ 0) →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L),
      ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ)
        (aux_sym_7857 : 𝒞.θ ≃ aux_sym_10374 g M) (aux_sym_3847 : 𝒞.Φ ≃ Frame g M) (y' : 𝒞.η → L') (κ : ℂ),
        i'.comp (algebraMap L L') = i ∧ finrank L L' ≤ F N ∧ κ ≠ 0 ∧ y ≠ 0 ∧
        (∀ G ∈ 𝒞.I, aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') G = 0) ∧
        (∃ α, aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') (𝒞.Δ α) ≠ 0) ∧
        ∀ f, i' (aeval (𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y') (𝒞.W f)) = κ * auxDef_8630 M τ (aux_sym_3847 f)

def computableDef_35 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankAevalDef F

def computableDef_23 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ intermediateFieldNumberFieldFinrankDef_8 F

def computableDef_161 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankRingHomDef_22 F

def computableDef_53 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankLogDef_6 F

def computableDef_49 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankLogDef_101 F

def computableDef_42 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ intermediateFieldNumberFieldFinrankDef_6 F

def computableDef_51 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldFinrankRingHomDef_51 F

def computableDef_95 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldRingHomAlgHomDef_10 F

def computableDef_116 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ intermediateFieldNumberFieldFinrankDef_35 F

def computableDef_168 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ intermediateFieldNumberFieldFinrankDef_27 F

def computableDef_121 : Prop := ∃ F : ℕ → ℕ, Computable F ∧ numberFieldMatrixFinrankDef_9 F

def computableDef_47 : Prop :=
  ∃ c₀ F : ℕ → ℕ, Computable c₀ ∧ Computable F ∧ intermediateFieldNumberFieldFinrankDef_23 c₀ F

end aux_sym_5167.aux_sym_6953
