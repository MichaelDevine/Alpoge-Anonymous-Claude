module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix8

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix PowerSeries WeierstrassCurve
open scoped MatrixGroups ModularForm Classical

def auxDef_12270 : ℕ := 2 ^ 2 ^ 2170

def weierstrassNumberFieldFinrankDef_50 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
    auxDef_12270 ≤ p → 120 * finrank ℚ F + 1 < p → ¬ weierstrassMatrixZmodDef_4 W p →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 47 / 48 * ht (aux_sym_4971 W) + log p ^ 4

def weierstrassNumberFieldFinrankDef_17 (c γ : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W →
    p.Prime → ¬ weierstrassMatrixZmodDef_4 W p → (p : ℝ) ≤ c * (finrank ℚ F + ht (aux_sym_4971 W)) ^ γ

def weierstrassNumberFieldFinrankDef_69 : Prop :=
  ∀ (c γ d : ℕ) (A : ℝ), weierstrassNumberFieldFinrankDef_17 c γ → aux_sym_6738 d (1 / 100) A →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (W : WeierstrassCurve F) (p : ℕ),
      W.Δ ≠ 0 → weierstrassRingHomComplexDef_3 W → p.Prime → ¬ weierstrassMatrixZmodDef_4 W p →
        (p : ℝ) ≤ auxDef_12270 + 120 * d + 1 + (c * 2 ^ γ * (42 * γ) ^ (21 * γ)) ^ 2 +
          c * (2 * (d + 100 * |A| * (1 + log |(discr F : ℝ)|))) ^ γ

def auxDef_9221 : Prop := weierstrassNumberFieldFinrankDef_50 → weierstrassNumberFieldFinrankDef_69

def matrixDetTraceDef_8 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod p))), 5 ≤ p → ¬ p ∣ Nat.card G →
    (∃ J : Matrix (Fin 2) (Fin 2) (ZMod p), J.trace = 0 ∧ J.det ≠ 0 ∧
      ∀ g ∈ G, g.1 * J = J * g.1 ∨ g.1 * J = -(J * g.1)) ∨
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) ∧
      ∀ g ∈ G, ∃ e ∈ Finset.Icc 1 5, g ^ e ∈ Subgroup.center (GL (Fin 2) (ZMod p))

noncomputable def weierstrassFinsetSumDef_2 {K : Type} [Field K] (W : WeierstrassCurve K) (p : ℕ)
    (T : W.toAffine.Point) : K :=
  (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
    (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄)) ^ 3 * weierstrassFinsetProdDef W p T / W.Δ

def numberFieldDef_194 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (W : WeierstrassCurve L) (p : ℕ) (T : W.toAffine.Point),
    W.Δ ≠ 0 → p.Prime → 5 ≤ p → addOrderOf T = p → ht (weierstrassFinsetSumDef_2 W p T) ≤ ht (aux_sym_4971 W) + 100 * log p

def auxDef_9398 {K : Type} [Field K] (j₀ u : K) (φ : K⟦X⟧) : Prop :=
  constantCoeff φ = 0 ∧ coeff 1 φ = u ∧ ∀ x y : K⟦X⟧, x = C j₀ + X → y = C j₀ + φ →
    (2 * derivative φ * derivative (derivative (derivative φ)) - 3 * derivative (derivative φ) ^ 2) *
        (x ^ 2 * (x - 1728) ^ 2 * (y ^ 2 * (y - 1728) ^ 2)) +
      derivative φ ^ 4 * (y ^ 2 - 1968 * y + 2654208) * (x ^ 2 * (x - 1728) ^ 2) =
      derivative φ ^ 2 * (x ^ 2 - 1968 * x + 2654208) * (y ^ 2 * (y - 1728) ^ 2)

def polyPowerSeriesCoeffDef_4 : Prop :=
  ∀ j₀ : ℤ, j₀ = 0 ∨ j₀ = 1728 → ∃ P : ℕ → Polynomial ℤ, (∀ n, (P n).natDegree ≤ n ∧
    ∀ i, ((P n).coeff i).natAbs ≤ (6 * (3 * n + 1).factorial) ^ (200 * n)) ∧
    ∀ (K : Type) [Field K] [CharZero K] (u : K) (φ : K⟦X⟧), u ≠ 0 → (auxDef_9398 (j₀ : K) u φ ↔
      ∀ n, ((6 * (3 * n + 1).factorial : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))

def auxDef_1142 {K : Type} [Field K] (p : ℕ) (j₀ : ℤ) (u : K) : Prop :=
  ∃ (a b : ℤ) (θ : K), (j₀ = 1728 ∧ θ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p ∧ u * p ^ 2 = (a + b * θ) ^ 4) ∨
    (j₀ = 0 ∧ θ ^ 2 + θ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p ∧ u * p ^ 3 = (a + b * θ) ^ 6)

def mvpolyPowerSeriesPrimeDef : Prop :=
  ∀ (p : ℕ) (j₀ : ℤ) (u : ℂ) (φ : ℂ⟦X⟧) (A : MvPolynomial (Fin 2) ℂ), p.Prime → 5 ≤ p →
    auxDef_1142 p j₀ u → auxDef_9398 (j₀ : ℂ) u φ → A ≠ 0 → A.degreeOf 1 ≤ p →
      MvPolynomial.aeval ![C (j₀ : ℂ) + X, C (j₀ : ℂ) + φ] A ≠ 0

def mvpolyPowerSeriesAevalDef : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧) (A : MvPolynomial (Fin 2) K) (δ : ℕ),
    j₀ = 0 ∨ j₀ = 1728 → u ≠ 0 → auxDef_9398 (j₀ : K) u φ → Irreducible A → (∀ i, A.degreeOf i ≤ δ) →
    (X : K⟦X⟧) ^ (60 * δ ^ 2 + 1) ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A →
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] A = 0

def auxDef_13038 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
    (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

def weierstrassNumberFieldAlgHomDef_5 {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F)
    (p : ℕ) (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  w.valuation L (6 * p : L) = 1 ∧ w.valuation L (algebraMap F L (W.c₄ ^ 3 / W.Δ)) ≤ 1 ∧
    ∃ σ : L ≃ₐ[F] L, auxDef_13038 w σ ∧
      Affine.Point.map (W' := W) (σ : L →ₐ[F] L) T ∈ AddSubgroup.zmultiples T ∧
      ∃ S : (W.baseChange L).toAffine.Point, p • S = 0 ∧
        (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep

def weierstrassNumberFieldPowerSeriesDef : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [NumberField L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (T : (W.baseChange L).toAffine.Point) (w : HeightOneSpectrum (𝓞 L)) (ξ : L), W.Δ ≠ 0 → p.Prime →
    5 ≤ p → addOrderOf T = p → IsPrimitiveRoot ξ 12 → weierstrassNumberFieldAlgHomDef_5 W p T w →
      ∃ (j₀ : ℤ) (u : L) (φ : L⟦X⟧), auxDef_1142 p j₀ u ∧ auxDef_9398 (j₀ : L) u φ ∧
        w.valuation L (aux_sym_4971 (W.baseChange L) - j₀) < 1 ∧ ∀ μ : ℕ,
          w.valuation L (coeff μ φ) ≤ 1 ∧ w.valuation L (weierstrassFinsetSumDef_2 (W.baseChange L) p T - j₀ -
            (trunc μ φ).eval (aux_sym_4971 (W.baseChange L) - j₀)) ≤
              w.valuation L (aux_sym_4971 (W.baseChange L) - j₀) ^ μ

def sumDef_17 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (W : WeierstrassCurve F) (p : ℕ) (T : (W.baseChange L).toAffine.Point)
    (S : Finset (HeightOneSpectrum (𝓞 L))), W.Δ ≠ 0 → p.Prime → auxDef_5059 ≤ p →
    addOrderOf T = p → (∀ w ∈ S, weierstrassNumberFieldAlgHomDef_5 W p T w) → ht (aux_sym_4971 W) ≤ log p ^ 3 ∨
      (∑ w ∈ S, (aux_sym_7900 w (algebraMap F L (aux_sym_4971 W * (aux_sym_4971 W - 1728))) : ℝ) *
        log (Ideal.absNorm w.asIdeal)) / finrank ℚ L ≤ ht (aux_sym_4971 W) / 5000 + log p ^ 3

def auxDef_3788 : Prop :=
  numberFieldDef_194 → polyPowerSeriesCoeffDef_4 → mvpolyPowerSeriesPrimeDef → mvpolyPowerSeriesAevalDef → weierstrassNumberFieldPowerSeriesDef → sumDef_17

def weierstrassGaloisNumberFieldDef_2 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
    (W : WeierstrassCurve F) (p e : ℕ) (S : (W.baseChange L).toAffine.Point)
    (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), W.Δ ≠ 0 → p.Prime → 5 ≤ p →
    e = 2 ∨ e = 3 → addOrderOf S = p → w.asIdeal.LiesOver v.asIdeal → v.valuation F (6 * p : F) = 1 →
    0 ≤ aux_sym_7900 v (aux_sym_4971 W) → ¬ (e : ℤ) ∣ aux_sym_7900 v W.Δ → ∃ σ : L ≃ₐ[F] L, auxDef_13038 w σ ∧
      (Affine.Point.map (W' := W) (σ : L →ₐ[F] L) S).xRep ≠ S.xRep ∧
      ∀ R : (W.baseChange L).toAffine.Point, p • R = 0 →
        (Affine.Point.map (W' := W) ((σ ^ e : L ≃ₐ[F] L) : L →ₐ[F] L) R).xRep = R.xRep

noncomputable def weierstrassNumberFieldFinrankDef_26 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (p e : ℕ) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F (6 * p : F) = 1 ∧ 0 ≤ aux_sym_7900 v (aux_sym_4971 W) ∧
    ¬ (e : ℤ) ∣ aux_sym_7900 v W.Δ), log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def AuxNs599 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → W.c₄ ≠ 0 →
    W.c₆ ≠ 0 → p.Prime → 5 ≤ p →
      finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤ 5 / 6 * ht (aux_sym_4971 W) + finrankIdealLogDef_4 (aux_sym_4971 W) + weierstrassNumberFieldFinrankDef_26 W p 2 +
        weierstrassNumberFieldFinrankDef_26 W p 3 + 20 * log p ∧
      (weierstrassNumberFieldRingHomDef_6 W p 2 → finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤
        23 / 24 * ht (aux_sym_4971 W) + finrankIdealLogDef_4 (aux_sym_4971 W) + 40 * log p) ∧
      (weierstrassNumberFieldRingHomDef_6 W p 10 → finrankIdealLogDef_6 (aux_sym_4971 W / 1728) ≤
        23 / 24 * ht (aux_sym_4971 W) + finrankIdealLogDef_4 (aux_sym_4971 W) + weierstrassNumberFieldFinrankDef_26 W p 3 + 40 * log p)

def weierstrassNumberFieldFinrankDef_28 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) (T : Fin 2 → auxDef_4766 W),
    W.Δ ≠ 0 → p.Prime → auxDef_5059 ≤ p → 2 * finrank ℚ F + 1 < p → (∀ i, addOrderOf (T i) = p) →
    T 1 ∉ AddSubgroup.zmultiples (T 0) →
    (∀ σ i, ∃ j, aux_sym_5431 W σ (T i) ∈ AddSubgroup.zmultiples (T j)) →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ weierstrassNumberFieldRingHomDef_6 W p (if p % 3 = 2 then 2 else 10)

def weierstrassNumberFieldFinrankDef_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ auxDef_4766 W) (G : Subgroup (GL (Fin 2) (ZMod p))), W.Δ ≠ 0 →
    auxDef_12270 ≤ p → 120 * finrank ℚ F + 1 < p → weierstrassZmodDef_3 W p e →
    (∀ σ, ∃ g ∈ G, ∀ v, aux_sym_5431 W σ (e v) = e (g.1 *ᵥ v)) →
    (Subgroup.center (GL (Fin 2) (ZMod p))).relIndex G ∈ ({12, 24, 60} : Finset ℕ) →
    (∀ g ∈ G, ∃ n ∈ Finset.Icc 1 5, g ^ n ∈ Subgroup.center (GL (Fin 2) (ZMod p))) →
      ht (aux_sym_4971 W) ≤ log p ^ 21 ∨ weierstrassNumberFieldRingHomDef_6 W p (if p % 3 = 2 then 2 else 10)

def weierstrassNumberFieldPrimeDef_8 : Prop :=
  weierstrassNumberFieldZmodDef → matrixSubgroupZmodDef_6 → matrixDetTraceDef_8 → sumDef_17 → weierstrassGaloisNumberFieldDef_2 → AuxNs599 →
    weierstrassNumberFieldFinrankDef_28 → weierstrassNumberFieldFinrankDef_22 → weierstrassNumberFieldFinrankDef_31 →
    (∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      3 ≤ p → ¬ weierstrassMatrixZmodDef_4 W p → finrankIdealLogDef_4 (aux_sym_4971 W) ≤ 2 / (p + 1) * ht (aux_sym_4971 W) + 80) →
      weierstrassNumberFieldFinrankDef_50

end AuxNs3019
