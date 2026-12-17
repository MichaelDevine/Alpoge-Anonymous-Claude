module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly12

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section Local

variable {L : Type} [Field L] [NumberField L]

noncomputable def auxDef_9287 (p A : ℕ) (w : HeightOneSpectrum (𝓞 L)) (j₁ j₂ : L) : ℝ :=
  (A / p : ℝ) * (min 0 (aux_sym_7900 w j₁ : ℝ) + min 0 (aux_sym_7900 w j₂ : ℝ))

def auxDef_1645 (p A N : ℕ) (ρ j₁ j₂ : L) (w : HeightOneSpectrum (𝓞 L)) (g : ℝ) : Prop :=
  auxDef_9287 p A w j₁ j₂ + N * g ≤ aux_sym_7900 w ρ

noncomputable def numberFieldFinrankIdealDef_28 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : aux_sym_7900 v (6 * p : F) = 0 ∧
      ((0 < -aux_sym_7900 v j ∧ -aux_sym_7900 v j < M) ∨ (0 < aux_sym_7900 v j ∧ ¬ (3 : ℤ) ∣ aux_sym_7900 v j) ∨
        (0 < aux_sym_7900 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ aux_sym_7900 v (j - 1728)))),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

end Local

def numberFieldFinrankIdealDef_25 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (ρ j₁ j₂ : L) (p N A : ℕ)
    (g : HeightOneSpectrum (𝓞 L) → ℝ),
    p.Prime → 0 < N → A ≤ 10 ^ 8 * p * N → ρ ≠ 0 → (∀ w, 0 ≤ g w) →
    (∀ w, auxDef_1645 p A N ρ j₁ j₂ w (g w)) →
    (∀ σ : L →+* ℂ,
      log ‖σ ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ j₁‖ + log⁺ ‖σ j₂‖ + log p ^ 3)) →
      (∑ᶠ w, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤
        2 * 10 ^ 30 * (ht j₁ + ht j₂ + log p ^ 3)

open Classical in
def aux_sym_3910 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W₁ W₂ : WeierstrassCurve K) (σ₀ : K →+* ℂ) (p : ℕ)
    [Fact p.Prime], W₁.Δ ≠ 0 → W₂.Δ ≠ 0 → 1000 ≤ p →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (ι : L →+* ℂ) (ζ : L) (W : Fin 2 → WeierstrassCurve K)
      (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point) (τ : Fin 2 → ℍ),
      W 0 = W₁ ∧ W 1 = W₂ ∧ IsPrimitiveRoot ζ p ∧ ι.comp (algebraMap K L) = σ₀ ∧
      (W₁ = W₂ → τ 0 = τ 1 ∧ ∀ v, (e 0 v).xRep 0 = (e 1 v).xRep 0) ∧
      (∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) ∧
      (∀ i, ∃ Λ : PeriodPair, weierstrassComplexDef_10 ((W i).map (ι.comp (algebraMap K L))) Λ ∧
        (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 →
          ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
            ι (algebraMap K L (W i).b₂) / 12) ∧
      (∀ (σ : L ≃ₐ[K] L) i (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
        (∀ v, WeierstrassCurve.Affine.Point.map (W' := W i) (σ : L →ₐ[K] L) (e i v) =
          e i (M.mulVec v)) →
          σ ζ = ζ ^ M.det.val) ∧
      ∀ (t : ZMod p) (N A r : ℕ) (b : Fin r → ℍ → ℂ) (β : Fin r → ℕ → aux_sym_540 p)
        (n : ℕ)
        (m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → aux_sym_540 p)
        (R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ), AuxNs1031 t N A r b β n m R →
        ∀ ψ : Matrix (Fin 2) (Fin 2) (ZMod p), ψ.det = t → ∃ ρ : L, ι ρ = R ψ (τ 0) (τ 1) ∧
          (∀ w, auxDef_9287 p A w (algebraMap K L (aux_sym_4971 W₁)) (algebraMap K L (aux_sym_4971 W₂)) ≤
            aux_sym_7900 w ρ) ∧
          ∀ σ : L →+* ℂ, ∃ (ψ' : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ₁ τ₂ : ℍ), ψ'.det = t ∧
            aux_sym_10519 τ₁ = σ (algebraMap K L (aux_sym_4971 W₁)) ∧ aux_sym_10519 τ₂ = σ (algebraMap K L (aux_sym_4971 W₂)) ∧
            σ ρ = R ψ' τ₁ τ₂

def weierstrassNumberFieldRingHomDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (σ : F →+* ℂ) (p M : ℕ), W.Δ ≠ 0 →
    weierstrassRingHomComplexDef_4 W σ →
    p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p →
      (p : ℝ) ^ (1 / 4 : ℝ) * numberFieldFinrankIdealDef_28 M p (aux_sym_4971 W) ≤
        10 ^ 36 * (ht (aux_sym_4971 W) + log p ^ 3)

def auxDef_3275 : Prop := AuxNs6016 → weierstrassNumberFieldRingHomDef_2

def auxDef_11502 : Prop := AuxNs6016 → weierstrassNumberFieldFinrankDef_41 ∧ weierstrassNumberFieldFinrankDef_47

def numberFieldPrimeLogDef_2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → numberFieldDef_207 F κ c →
    ∀ (j : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * numberFieldFinrankIdealDef_28 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j ≤
        10 ^ 36 * (ht j + log p ^ 3) →
        ht j + 1 ≤ 100 * (1 + c) * log p / (1 - 5 * κ / 6)

def auxDef_7948 : Prop :=
  numberFieldPrimeLogDef_2 → weierstrassNumberFieldRingHomDef_2 → weierstrassNumberFieldFinrankDef_41 → weierstrassNumberFieldFinrankDef_65

def numberFieldDef_110 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (j : F) : Prop :=
  aux_sym_7900 v j < 0 ∨ (0 < aux_sym_7900 v j ∧ ¬ (3 : ℤ) ∣ aux_sym_7900 v j) ∨
    (0 < aux_sym_7900 v (j - 1728) ∧ ¬ (2 : ℤ) ∣ aux_sym_7900 v (j - 1728))

noncomputable def numberFieldFinrankIdealDef_24 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : aux_sym_7900 v (6 * p : F) = 0 ∧ -(M : ℤ) < aux_sym_7900 v j₁ ∧
      -(M : ℤ) < aux_sym_7900 v j₂ ∧ (numberFieldDef_110 v j₁ ∨ numberFieldDef_110 v j₂)),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def weierstrassNumberFieldPrimeDef_17 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W₁ W₂ : WeierstrassCurve F) (p M : ℕ), W₁.Δ ≠ 0 →
    W₂.Δ ≠ 0 → weierstrassRingHomComplexDef_2 W₁ W₂ → p.Prime → 1000 ≤ p → 1 ≤ M → M ^ 2 ≤ p → auxDef_14281 W₁ W₂ p →
      (p : ℝ) ^ (1 / 4 : ℝ) * numberFieldFinrankIdealDef_24 M p (aux_sym_4971 W₁) (aux_sym_4971 W₂) ≤
        10 ^ 36 * (ht (aux_sym_4971 W₁) + ht (aux_sym_4971 W₂) + log p ^ 3)

def auxDef_7678 : Prop := AuxNs6016 → weierstrassNumberFieldPrimeDef_17

def numberFieldPrimeLogDef : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (κ c : ℝ), 1 ≤ κ → κ < 6 / 5 → 0 ≤ c → numberFieldDef_207 F κ c →
    ∀ (j₁ j₂ : F) (p : ℕ), p.Prime →
      10 ^ 40 * (log p ^ 3 + 1) ≤ (1 - 5 * κ / 6) * (p : ℝ) ^ (1 / 4 : ℝ) →
      (p : ℝ) ^ (1 / 4 : ℝ) * numberFieldFinrankIdealDef_24 ⌈8 / (1 - 5 * κ / 6)⌉₊ p j₁ j₂ ≤
        10 ^ 36 * (ht j₁ + ht j₂ + log p ^ 3) →
        ht j₁ + ht j₂ + 1 ≤ 200 * (1 + c) * log p / (1 - 5 * κ / 6)

end AuxNs3019
