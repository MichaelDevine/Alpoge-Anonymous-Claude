module
public import Proofs.AbelianHeights.CorollariesCardZmod

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

noncomputable def normIntegralDef (g : ℍ → ℂ) (s : Set ℍ) : ℝ≥0∞ :=
  ∫⁻ z in ((↑) : ℍ → ℂ) '' s, ‖g (ofComplex z)‖ₑ ^ 2

def ideal_exists_lem (h Y : ℝ) : Set ℍ := {τ | 0 ≤ τ.re ∧ τ.re < h ∧ Y ≤ τ.im}

def IsMeasurableDvdPred : Prop :=
  ∀ (g : ℍ → ℂ) (γ : SL(2, ℤ)) (s : Set ℍ), MeasurableSet (((↑) : ℍ → ℂ) '' s) →
    normIntegralDef (g ∣[(2 : ℤ)] γ) s = normIntegralDef g ((fun τ => γ • τ) '' s)

def IsHasSumNormSumEqZeroPred : Prop :=
  ∀ (g : ℍ → ℂ) (h Y : ℝ) (b : ℕ → ℂ), 0 < h → 0 < Y → b 0 = 0 →
    (∀ τ : ℍ, HasSum (fun n : ℕ => b n * Function.Periodic.qParam h τ ^ n) (g τ)) →
      normIntegralDef g (ideal_exists_lem h Y) =
        ∑' n : ℕ, ENNReal.ofReal (h ^ 2 * ‖b n‖ ^ 2 * exp (-4 * π * n * Y / h) / (4 * π * n)) ∧
      normIntegralDef g (ideal_exists_lem h Y) ≠ ⊤

def CombinatoricsGraphNs1050 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), 1 ≤ M →
    CoreArithmeticNs2810 f a → IsCardAbsLePred a → ∀ Y : ℝ, 0 < Y →
      normIntegralDef f (ideal_exists_lem 1 Y) ≤ ENNReal.ofReal (C * Y ^ (-1 - δ))

def IsConvexMeasureEqPred16 : Prop := IsHasSumNormSumEqZeroPred → CombinatoricsGraphNs954 → CombinatoricsGraphNs1050

def CombinatoricsGraphNs310 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    ENNReal.ofReal (normSumIntegralDef f) =
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ∧
    ENNReal.ofReal (normSumIntegralDef f) ≤ 2 * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})

def IsConvexMeasureEqPred54 : Prop := IsHasSumNormSumEqZeroPred → IsMeasurableDvdPred → CombinatoricsGraphNs310

def NcardAbsStruct2 : Prop :=
  ∀ (M : ℕ) (τ : ℍ) (c₀ d₀ : ℤ), 1 ≤ M → 1 / 2 ≤ τ.im → τ.im ≤ 2 * M →
    ∃ s : Finset (ℤ × ℤ), 2 * M ≤ s.card ∧ ∀ v ∈ s, v ≠ 0 ∧ v.1 ≡ c₀ [ZMOD M] ∧ v.2 ≡ d₀ [ZMOD M] ∧
      ‖(v.1 : ℂ) * τ + v.2‖ ^ 2 ≤ 8 * (M : ℝ) ^ 3 * τ.im

def IsContAbsSumLePred2 : Prop :=
  ∀ (g : ℍ → ℂ) (Y : ℝ) (s : Set SL(2, ℤ)), Continuous g → (∀ τ : ℍ, g (ModularGroup.T • τ) = g τ) →
    (∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') →
      ∑' γ : s, normIntegralDef (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
        (ModularGroup.fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ 2 * normIntegralDef g (ideal_exists_lem 1 Y)

def IsConvexMeasureEqPred170 : Prop := IsMeasurableDvdPred → IsContAbsSumLePred2

def IsAbsSumLePred : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2), 1 ≤ M →
    (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) ≤
      2 * ∑' k : ℕ, normIntegralDef f (ideal_exists_lem 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)))

def IsPolynomialRingsEqPred388 : Prop := NcardAbsStruct2 → IsContAbsSumLePred2 → IsAbsSumLePred

def IsConvexMeasureEqPred212 : Prop := CombinatoricsGraphNs1050 → CombinatoricsGraphNs310 → IsAbsSumLePred → CombinatoricsGraphNs954 → IsAbelianHeightsExistsPred214

def IsConvexMeasureExistsPred116 (M : ℕ) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ) (w : ℂ) : Prop :=
  ∃ τ : Fin k → ℍ, (∀ i, c * abelianHeightsDef_800 a (τ i) - w ∈ L.lattice) ∧
    ∀ i j, ∀ γ ∈ Gamma0 M, γ • τ i = τ j → i = j

def IsAbsNeZeroPred36 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair) (k : ℕ), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → CoreArithmeticNs2810 f a → IsOpen {w | IsConvexMeasureExistsPred116 M a c L k w}

def IsConvexMeasureEqPred248 : Prop := ComplexAnalyticNs44 → IsAbsNeZeroPred36

def IsAbsExistsPred72 : Prop :=
  ∀ (M : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (c : ℕ) (L : PeriodPair), 1 ≤ M → 1 ≤ c →
    a 1 ≠ 0 → CoreArithmeticNs2810 f a → IsAbelianHeightsMemPred4 (Gamma0 M) a c L → ∃ B : Set ℂ, B.Countable ∧
      ∀ k : ℕ, closure {w | IsConvexMeasureExistsPred116 M a c L k w} ⊆ B ∪ {w | IsConvexMeasureExistsPred116 M a c L k w}

def IsConvexMeasureEqPred222 : Prop := ComplexAnalyticNs44 → IsAbsExistsPred72

def IsDiffOnDiffMeasurableEqZeroPred : Prop :=
  ∀ (g : ℂ → ℂ) (U s : Set ℂ), IsOpen U → DifferentiableOn ℂ g U → s ⊆ U → MeasurableSet s →
    {z ∈ U | deriv g z = 0}.Countable →
      AEMeasurable (fun w : ℂ => ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞)) ∧
      ∫⁻ w : ℂ, ((s ∩ g ⁻¹' {w}).encard : ℝ≥0∞) = ∫⁻ z in s, ‖deriv g z‖ₑ ^ 2

def IsMeasurableSumIntegralLePred : Prop :=
  ∀ (L : PeriodPair) (n : ℂ → ℝ≥0∞) (k : ℝ≥0∞), AEMeasurable n →
    ((∀ᵐ w : ℂ, k ≤ ∑' l : L.lattice, n (w + l)) → k * ENNReal.ofReal (absDef_354 L) ≤ ∫⁻ w, n w) ∧
    ((∀ᵐ w : ℂ, ∑' l : L.lattice, n (w + l) ≤ k) → ∫⁻ w, n w ≤ k * ENNReal.ofReal (absDef_354 L)) ∧
    0 < absDef_354 L

def IsConvexMeasureEqPred36 : Prop :=
  ComplexAnalyticNs44 → IsAbsNeZeroPred36 → IsAbsExistsPred72 → IsDiffOnDiffMeasurableEqZeroPred → IsMeasurableSumIntegralLePred → CombinatoricsGraphNs310 → IsAbelianHeightsExistsPred232

def IsConvexMeasureEqPred96 : Prop :=
  ComplexAnalyticNs44 → IsDiffOnDiffMeasurableEqZeroPred → IsMeasurableSumIntegralLePred → CombinatoricsGraphNs310 → IsAbelianHeightsExistsPred232 → IsAbelianHeightsNeZeroPred82

def IsPrimeSumMemPred2 : Prop :=
  ∀ (N p : ℕ) (g : ℍ → ℂ) (β : SL(2, ℤ)), p.Prime → β 0 0 = 1 → β 1 0 = -N → (p : ℤ) ∣ β 1 1 →
    (∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) → ∀ γ ∈ Gamma0 N,
      (g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)) ∣[(2 : ℤ)] γ =
        g + ∑ j ∈ Finset.range p, g ∣[(2 : ℤ)] (β * ModularGroup.T ^ j)

def IsPrimeNeZeroPred34 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (e : ℤ), p.Prime → CoreArithmeticNs2810 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = e * a n) → p ∣ M

def IsConvexMeasureEqPred24 : Prop := IsPrimeSumMemPred2 → IsPrimeNeZeroPred34

def IsPrimeNeZeroPred26 : Prop :=
  ∀ (M p : ℕ) (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ), p.Prime → CoreArithmeticNs2810 f a → a 1 ≠ 0 →
    (∀ n, a (p * n) = 0) → p ^ 2 ∣ M

def IsConvexMeasureEqPred218 : Prop := IsPrimeSumMemPred2 → IsPrimeNeZeroPred34 → IsPrimeNeZeroPred26

def IsConvexMeasureEqPred80 : Prop := IsPrimeLePred22 → IsPrimeNeZeroPred34 → IsPrimeNeZeroPred26 → IsAbelianHeightsNeZeroPred66

def IsMatrixPrimeExistsPred14 : Prop :=
  ∀ (N p k : ℕ), p.Prime → p ∣ N → ∀ γ ∈ Gamma0 N, ∃ (ρ : Equiv.Perm (Fin (p ^ k)))
    (δ : Fin (p ^ k) → SL(2, ℤ)), ∀ i, δ i * γ⁻¹ ∈ Gamma1 N ∧
      !![1, ((i : ℕ) : ℤ); 0, (p : ℤ) ^ k] * (γ : Matrix (Fin 2) (Fin 2) ℤ) =
        (δ i : Matrix (Fin 2) (Fin 2) ℤ) * !![1, ((ρ i : ℕ) : ℤ); 0, (p : ℤ) ^ k]

def IsConvexMeasureEqPred72 : Prop := ComplexAnalyticNs44 → IsMatrixPrimeExistsPred14 → IsPrimeLePred22 → IsAbelianHeightsExistsPred192

end Corollaries
