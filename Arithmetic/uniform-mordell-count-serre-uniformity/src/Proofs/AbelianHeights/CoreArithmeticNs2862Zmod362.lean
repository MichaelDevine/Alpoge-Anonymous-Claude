module
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862

open AbcStatement Real Matrix
open scoped Classical

noncomputable def zmodDef_362 (Λ : PeriodPair) (p : ℕ) (t s : ℂ) : Fin 2 → ℂ :=
  ![Λ.ω₁ / 2 + t * Λ.ω₁ / p, Λ.ω₂ / 2 + (t + s) * Λ.ω₂ / p]

def IsZmodPropPred12 (Λ : PeriodPair) (p : ℕ) (l Y : ℝ) (ω : ℂ) (S : ℂ → ℂ)
    (G : (Fin 2 → ZMod p) → ℂ → ℂ) : Prop :=
  (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
    AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
      ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
      (ω / 2 + t * ω / p + polynomialRingsDef_88 Λ a ∉ Λ.lattice →
        G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + polynomialRingsDef_88 Λ a))

noncomputable def mvpolyPolySumDef_24 {p : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ) : ℂ :=
  ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))

noncomputable def abelianHeightsDef_318 (l : ℝ) (T : ℕ) : ℕ := 2 * ⌈l ^ 2 * T / l ^ 7⌉₊ + 1

noncomputable def polynomialRingsDef_716 (p N T : ℕ) (l w : ℝ) : ℝ :=
  p ^ 4 * (N * 2 ^ T * Real.exp l) * ((p / w) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1

noncomputable def expDef_60 (p N T : ℕ) (l w : ℝ) : ℝ :=
  5 * (2 * T : ℕ) * (60 * abelianHeightsDef_318 l T * Real.exp (-(3 * l ^ 2 * T)) +
      30 * polynomialRingsDef_716 p N T l w * Real.exp (-π * abelianHeightsDef_318 l T * l ^ 7)) +
    4 * polynomialRingsDef_716 p N T l w * Real.exp (-l ^ 2) ^ (2 * T)

noncomputable def expDef_12 (p T : ℕ) (l : ℝ) : ℝ := Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))

def IsAbelianHeightsEqZeroPred16 : Prop :=
  ∀ (F : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) (k : ℕ), AnalyticAt ℂ F x →
    (∀ a ≤ k, iteratedDeriv k (fun t : ℂ => F (x + t • (![1, (a : ℂ)] : Fin 2 → ℂ))) 0 = 0) →
      ∀ v, iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = 0

def IsMatrixZmodEqPred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (z : Fin 2 → ℂ),
    (∀ (i : Fin 2) (a : Fin 2 → ZMod p), z i + polynomialRingsDef_88 Λ a ∉ Λ.lattice) → AnalyticAt ℂ (matrixSumMatrixDef_6 Λ c) z

def CoreArithmeticNs2524 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (i : Fin 2) (u : ℂ) (a : Fin 2 → ZMod p), Odd p →
    ArtinGaloisNs2306 Λ → ‖u‖ ≤ 1 / 4 →
      ![Λ.ω₁, Λ.ω₂] i / 2 + u * ![Λ.ω₁, Λ.ω₂] i / p + polynomialRingsDef_88 Λ a ∉ Λ.lattice

def IsDiffOnDiffNormLePred4 : Prop :=
  ∀ (f : ℂ → ℂ) (R B : ℝ) (k : ℕ), 0 < R → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) → ‖iteratedDeriv k f 0‖ ≤ k.factorial * B / R ^ k

def IsAnalyticNormAbsLePred : Prop :=
  ∀ (Φ : ℂ → ℂ → ℂ) (Y M ε r : ℝ) (n₁ n₂ : ℕ), Odd n₁ → 1 ≤ Y → 1 ≤ n₂ → 0 < r → r ≤ 1 / 2 →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => Φ t s) {t | |t.im| ≤ Y}) →
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (Φ t) (Metric.closedBall 0 1)) →
    (∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → Φ (t + 1) s = Φ t s ∧ ‖Φ t s‖ ≤ M) →
    (∀ i < n₁, ∀ j < n₂,
      ‖Φ ((i : ℕ) / n₁) (r * Complex.exp (2 * π * Complex.I * (j : ℕ) / n₂))‖ ≤ ε) →
    ∀ t s : ℂ, |t.im| ≤ 1 / n₁ → ‖s‖ ≤ r →
      ‖Φ t s‖ ≤ 5 * n₂ * (60 * n₁ * ε + 30 * M * Real.exp (-π * n₁ * Y)) + 4 * M * r ^ n₂

def IsAbelianHeightsEqPred530 : Prop := CombinatoricsGraphNs1050 → IsMatrixLinearLePred108 → IsAnalyticNormAbsLePred

def IsAbsZmodLePred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ)
    (i : Fin 2), 0 ≤ Y → IsZmodPropPred12 Λ p l Y (![Λ.ω₁, Λ.ω₂] i) S G →
      ∀ a (t : ℂ), |t.im| ≤ Y + 1 → G a (t + 1) = G (a + Pi.single i 1) t

def IsAnalyticMatrixNormLePred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y B : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 ≤ Y →
    IsZmodPropPred12 Λ p l Y Λ.ω₁ S G → IsZmodPropPred12 Λ p l Y Λ.ω₂ S' G' → (∀ m, c (m + 1) = c m) →
    (∀ m, ‖c m‖ ≤ B) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => mvpolyPolySumDef_24 G G' c t s) {t | |t.im| ≤ Y}) ∧
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (mvpolyPolySumDef_24 G G' c t) (Metric.closedBall 0 1)) ∧
    ∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → mvpolyPolySumDef_24 G G' c (t + 1) s = mvpolyPolySumDef_24 G G' c t s ∧
      ‖mvpolyPolySumDef_24 G G' c t s‖ ≤ p ^ 4 * B * ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) ^ 2

def CombinatoricsGraphNs70 : Prop := IsAbsZmodLePred → IsAnalyticMatrixNormLePred

def IsMatrixNormZmodLePred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S S' : ℂ → ℂ) (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ), Odd p → ArtinGaloisNs2306 Λ → 0 ≤ Y →
    IsZmodPropPred12 Λ p l Y Λ.ω₁ S G → IsZmodPropPred12 Λ p l Y Λ.ω₂ S' G' → ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      mvpolyPolySumDef_24 G G' c t s = S t * S' (t + s) * matrixSumMatrixDef_6 Λ c (zmodDef_362 Λ p t s)

def IsAbelianHeightsEqPred898 : Prop := CoreArithmeticNs2524 → IsMatrixNormZmodLePred

def IsMatrixNormAbsLePred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (S S' : ℂ → ℂ)
    (Φ : ℂ → ℂ → ℂ) (a k n : ℕ) (r R E σ : ℝ), Odd p → ArtinGaloisNs2306 Λ → 1 ≤ n → 0 < R → 0 < σ →
    r ≤ 1 / n → r ≤ 1 / 4 → p * (a + 1) * R ≤ r * ‖Λ.ω₁‖ →
    (∀ t : ℂ, ‖t‖ ≤ r → σ ≤ ‖S t‖ ∧ σ ≤ ‖S' t‖) →
    (∀ t s : ℂ, |t.im| ≤ 1 / n → ‖s‖ ≤ r → ‖Φ t s‖ ≤ E) →
    (∀ t s : ℂ, ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      Φ t s = S t * S' (t + s) * matrixSumMatrixDef_6 Λ c (zmodDef_362 Λ p t s)) →
      ‖matrixZmodDef_36 Λ c ![1, (a : ℕ)] k‖ ≤ k.factorial * E / (σ ^ 2 * R ^ k)

def CoreArithmeticNs1108 : Prop := IsMatrixZmodEqPred → CoreArithmeticNs2524 → IsDiffOnDiffNormLePred4 → IsMatrixNormAbsLePred

def IsExpLePred22 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N →
      (5 * polynomialRingsDef_716 p N T l w / Real.exp (-(3 * l ^ 2 * T))) ^ (2 * (abelianHeightsDef_318 l T * (2 * T))) <
        ((2 ^ T : ℕ) + 1 : ℝ) ^ N

def IsExpLePred4 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
      Real.exp (-l ^ 2) ≤ 1 / abelianHeightsDef_318 l T ∧ Real.exp (-l ^ 2) ≤ 1 / (8 * l) ∧ ∀ k < T,
        k.factorial * expDef_60 p N T l w /
            (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_12 p T l ^ k) < Real.exp (-(l ^ 2 * T / 10))

def IsMatrixExpNormLePred : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (N T : ℕ) (l : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
    3 ≤ p → Odd p → 10 ^ 8 ≤ l → ArtinGaloisNs2306 Λ → ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
    IsZmodPropPred12 Λ p l (l ^ 7) Λ.ω₁ S G → IsZmodPropPred12 Λ p l (l ^ 7) Λ.ω₂ S' G' →
    (∀ m, c (m + 1) = c m) → (∀ m, ‖c m‖ ≤ N * 2 ^ T * Real.exp l) →
    (∀ i < abelianHeightsDef_318 l T, ∀ j < 2 * T, ‖mvpolyPolySumDef_24 G G' c ((i : ℕ) / abelianHeightsDef_318 l T)
        (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤
          Real.exp (-(3 * l ^ 2 * T))) →
    ∀ a ≤ T, ∀ k < T, ‖matrixZmodDef_36 Λ c ![1, (a : ℕ)] k‖ < Real.exp (-(l ^ 2 * T / 10))

def CoreArithmeticNs1550 : Prop :=
  IsAnalyticNormAbsLePred → IsAnalyticMatrixNormLePred → IsMatrixNormZmodLePred → IsMatrixNormAbsLePred → IsExpLePred4 → IsMatrixExpNormLePred

def CoreArithmeticNs1072 : Prop :=
  IsAbelianHeightsEqZeroPred16 → IsMatrixZmodEqPred → CoreArithmeticNs2524 → CombinatoricsGraphNs680 → IsAnalyticMatrixNormLePred →
    IsExpLePred22 → IsMatrixExpNormLePred → IsAnalyticExpNormExistsPred → IsMatrixPrimeNormLePred2

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2862
