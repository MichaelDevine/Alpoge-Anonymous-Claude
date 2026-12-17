module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField6

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs4897

open aux_sym_4157 Real Matrix
open scoped Classical

noncomputable def complexDef_570 (Λ : PeriodPair) (p : ℕ) (t s : ℂ) : Fin 2 → ℂ :=
  ![Λ.ω₁ / 2 + t * Λ.ω₁ / p, Λ.ω₂ / 2 + (t + s) * Λ.ω₂ / p]

def weierstrassZmodComplexDef_4 (Λ : PeriodPair) (p : ℕ) (l Y : ℝ) (ω : ℂ) (S : ℂ → ℂ)
    (G : (Fin 2 → ZMod p) → ℂ → ℂ) : Prop :=
  (∀ t, S (t + 1) = S t) ∧ (∀ t, ‖t‖ ≤ 1 / (8 * l) → (8 * l) ^ (-(12 * l * Y)) ≤ ‖S t‖) ∧ ∀ a,
    AnalyticOnNhd ℂ (G a) {t | |t.im| ≤ Y + 1} ∧ ∀ t : ℂ, |t.im| ≤ Y + 1 →
      ‖G a t‖ ≤ (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) ∧
      (ω / 2 + t * ω / p + aux_sym_728 Λ a ∉ Λ.lattice →
        G a t = S t * Λ.weierstrassP (ω / 2 + t * ω / p + aux_sym_728 Λ a))

noncomputable def sumDef_71 {p : ℕ} [NeZero p] (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ) : ℂ :=
  ∑ m, c m * (G (m 0) t * G' (m 1) (t + s))

noncomputable def auxDef_4828 (l : ℝ) (T : ℕ) : ℕ := 2 * ⌈l ^ 2 * T / l ^ 7⌉₊ + 1

noncomputable def auxDef_8000 (p N T : ℕ) (l w : ℝ) : ℝ :=
  p ^ 4 * (N * 2 ^ T * Real.exp l) * ((p / w) ^ 2 * Real.exp (150 * l * (l ^ 7) ^ 2)) ^ 2 + 1

noncomputable def expDef_65 (p N T : ℕ) (l w : ℝ) : ℝ :=
  5 * (2 * T : ℕ) * (60 * auxDef_4828 l T * Real.exp (-(3 * l ^ 2 * T)) +
      30 * auxDef_8000 p N T l w * Real.exp (-π * auxDef_4828 l T * l ^ 7)) +
    4 * auxDef_8000 p N T l w * Real.exp (-l ^ 2) ^ (2 * T)

noncomputable def expDef_11 (p T : ℕ) (l : ℝ) : ℝ := Real.exp (-l ^ 2) / (p * (T + 1) * Real.exp (l / 100))

def complexAnalyticDerivDef_14 : Prop :=
  ∀ (F : (Fin 2 → ℂ) → ℂ) (x : Fin 2 → ℂ) (k : ℕ), AnalyticAt ℂ F x →
    (∀ a ≤ k, iteratedDeriv k (fun t : ℂ => F (x + t • (![1, (a : ℂ)] : Fin 2 → ℂ))) 0 = 0) →
      ∀ v, iteratedDeriv k (fun t : ℂ => F (x + t • v)) 0 = 0

def matrixZmodComplexDef_2 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (z : Fin 2 → ℂ),
    (∀ (i : Fin 2) (a : Fin 2 → ZMod p), z i + aux_sym_728 Λ a ∉ Λ.lattice) → AnalyticAt ℂ (matrixComplexSumDef_6 Λ c) z

def AuxNs4310 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (i : Fin 2) (u : ℂ) (a : Fin 2 → ZMod p), Odd p →
    AuxStruct253 Λ → ‖u‖ ≤ 1 / 4 →
      ![Λ.ω₁, Λ.ω₂] i / 2 + u * ![Λ.ω₁, Λ.ω₂] i / p + aux_sym_728 Λ a ∉ Λ.lattice

def complexDerivDistDef_13 : Prop :=
  ∀ (f : ℂ → ℂ) (R B : ℝ) (k : ℕ), 0 < R → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f z‖ ≤ B) → ‖iteratedDeriv k f 0‖ ≤ k.factorial * B / R ^ k

def complexDistNormDef_7 : Prop :=
  ∀ (Φ : ℂ → ℂ → ℂ) (Y M ε r : ℝ) (n₁ n₂ : ℕ), Odd n₁ → 1 ≤ Y → 1 ≤ n₂ → 0 < r → r ≤ 1 / 2 →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => Φ t s) {t | |t.im| ≤ Y}) →
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (Φ t) (Metric.closedBall 0 1)) →
    (∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → Φ (t + 1) s = Φ t s ∧ ‖Φ t s‖ ≤ M) →
    (∀ i < n₁, ∀ j < n₂,
      ‖Φ ((i : ℕ) / n₁) (r * Complex.exp (2 * π * Complex.I * (j : ℕ) / n₂))‖ ≤ ε) →
    ∀ t s : ℂ, |t.im| ≤ 1 / n₁ → ‖s‖ ≤ r →
      ‖Φ t s‖ ≤ 5 * n₂ * (60 * n₁ * ε + 30 * M * Real.exp (-π * n₁ * Y)) + 4 * M * r ^ n₂

def auxDef_6188 : Prop := AuxNs6621 → auxDef_9870 → complexDistNormDef_7

def zmodComplexDef_12 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S : ℂ → ℂ) (G : (Fin 2 → ZMod p) → ℂ → ℂ)
    (i : Fin 2), 0 ≤ Y → weierstrassZmodComplexDef_4 Λ p l Y (![Λ.ω₁, Λ.ω₂] i) S G →
      ∀ a (t : ℂ), |t.im| ≤ Y + 1 → G a (t + 1) = G (a + Pi.single i 1) t

def matrixZmodComplexDef_4 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y B : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ), 0 ≤ Y →
    weierstrassZmodComplexDef_4 Λ p l Y Λ.ω₁ S G → weierstrassZmodComplexDef_4 Λ p l Y Λ.ω₂ S' G' → (∀ m, c (m + 1) = c m) →
    (∀ m, ‖c m‖ ≤ B) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → AnalyticOnNhd ℂ (fun t => sumDef_71 G G' c t s) {t | |t.im| ≤ Y}) ∧
    (∀ t : ℂ, |t.im| ≤ Y → AnalyticOnNhd ℂ (sumDef_71 G G' c t) (Metric.closedBall 0 1)) ∧
    ∀ t s : ℂ, |t.im| ≤ Y → ‖s‖ ≤ 1 → sumDef_71 G G' c (t + 1) s = sumDef_71 G G' c t s ∧
      ‖sumDef_71 G G' c t s‖ ≤ p ^ 4 * B * ((p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2)) ^ 2

def AuxNs623 : Prop := zmodComplexDef_12 → matrixZmodComplexDef_4

def matrixZmodComplexDef_5 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (l Y : ℝ) (S S' : ℂ → ℂ) (G G' : (Fin 2 → ZMod p) → ℂ → ℂ)
    (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (t s : ℂ), Odd p → AuxStruct253 Λ → 0 ≤ Y →
    weierstrassZmodComplexDef_4 Λ p l Y Λ.ω₁ S G → weierstrassZmodComplexDef_4 Λ p l Y Λ.ω₂ S' G' → ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      sumDef_71 G G' c t s = S t * S' (t + s) * matrixComplexSumDef_6 Λ c (complexDef_570 Λ p t s)

def auxDef_10866 : Prop := AuxNs4310 → matrixZmodComplexDef_5

def matrixZmodComplexDef_6 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (S S' : ℂ → ℂ)
    (Φ : ℂ → ℂ → ℂ) (a k n : ℕ) (r R E σ : ℝ), Odd p → AuxStruct253 Λ → 1 ≤ n → 0 < R → 0 < σ →
    r ≤ 1 / n → r ≤ 1 / 4 → p * (a + 1) * R ≤ r * ‖Λ.ω₁‖ →
    (∀ t : ℂ, ‖t‖ ≤ r → σ ≤ ‖S t‖ ∧ σ ≤ ‖S' t‖) →
    (∀ t s : ℂ, |t.im| ≤ 1 / n → ‖s‖ ≤ r → ‖Φ t s‖ ≤ E) →
    (∀ t s : ℂ, ‖t‖ ≤ 1 / 4 → ‖t + s‖ ≤ 1 / 4 →
      Φ t s = S t * S' (t + s) * matrixComplexSumDef_6 Λ c (complexDef_570 Λ p t s)) →
      ‖matrixZmodComplexDef_19 Λ c ![1, (a : ℕ)] k‖ ≤ k.factorial * E / (σ ^ 2 * R ^ k)

def AuxNs2009 : Prop := matrixZmodComplexDef_2 → AuxNs4310 → complexDerivDistDef_13 → matrixZmodComplexDef_6

def expDef_73 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 → T ^ 2 ≤ 10 ^ 13 * N →
      (5 * auxDef_8000 p N T l w / Real.exp (-(3 * l ^ 2 * T))) ^ (2 * (auxDef_4828 l T * (2 * T))) <
        ((2 ^ T : ℕ) + 1 : ℝ) ^ N

def expDef_9 : Prop :=
  ∀ (p N T : ℕ) (l w : ℝ), 3 ≤ p → 10 ^ 8 ≤ l → 0 < w → w⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
      Real.exp (-l ^ 2) ≤ 1 / auxDef_4828 l T ∧ Real.exp (-l ^ 2) ≤ 1 / (8 * l) ∧ ∀ k < T,
        k.factorial * expDef_65 p N T l w /
            (((8 * l) ^ (-(12 * l * l ^ 7))) ^ 2 * expDef_11 p T l ^ k) < Real.exp (-(l ^ 2 * T / 10))

def matrixZmodComplexDef_3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (Λ : PeriodPair) (N T : ℕ) (l : ℝ) (S S' : ℂ → ℂ)
    (G G' : (Fin 2 → ZMod p) → ℂ → ℂ) (c : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ),
    3 ≤ p → Odd p → 10 ^ 8 ≤ l → AuxStruct253 Λ → ‖Λ.ω₁‖⁻¹ ≤ Real.exp (l / 100) →
    (p : ℝ) ≤ Real.exp (l / 100) → l ^ 15 ≤ T → T ≤ p ^ 2 → N ≤ p ^ 4 →
    weierstrassZmodComplexDef_4 Λ p l (l ^ 7) Λ.ω₁ S G → weierstrassZmodComplexDef_4 Λ p l (l ^ 7) Λ.ω₂ S' G' →
    (∀ m, c (m + 1) = c m) → (∀ m, ‖c m‖ ≤ N * 2 ^ T * Real.exp l) →
    (∀ i < auxDef_4828 l T, ∀ j < 2 * T, ‖sumDef_71 G G' c ((i : ℕ) / auxDef_4828 l T)
        (Real.exp (-l ^ 2) * Complex.exp (2 * π * Complex.I * (j : ℕ) / (2 * T : ℕ)))‖ ≤
          Real.exp (-(3 * l ^ 2 * T))) →
    ∀ a ≤ T, ∀ k < T, ‖matrixZmodComplexDef_19 Λ c ![1, (a : ℕ)] k‖ < Real.exp (-(l ^ 2 * T / 10))

def AuxNs2686 : Prop :=
  complexDistNormDef_7 → matrixZmodComplexDef_4 → matrixZmodComplexDef_5 → matrixZmodComplexDef_6 → expDef_9 → matrixZmodComplexDef_3

def AuxNs1957 : Prop :=
  complexAnalyticDerivDef_14 → matrixZmodComplexDef_2 → AuxNs4310 → AuxNs4313 → matrixZmodComplexDef_4 →
    expDef_73 → matrixZmodComplexDef_3 → weierstrassZmodComplexDef_2 → matrixZmodPrimeDef_25

end AuxNs3019.AuxNs6114.AuxNs4897
