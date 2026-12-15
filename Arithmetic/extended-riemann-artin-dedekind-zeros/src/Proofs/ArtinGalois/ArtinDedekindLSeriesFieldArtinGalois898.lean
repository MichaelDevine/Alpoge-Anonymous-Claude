module

public import Proofs.CoreArithmetic.ArtinDedekindLSeriesAbelianHeightsNs136
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisNs408
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmetic2130
public import Proofs.ArtinGalois.AnalyticZeroFreeFrobeniusConvexMeasureNs2038

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

def artinGaloisDef_898 (β₀ η : ℝ) : ℤ := ⌈β₀ / η⌉

def IsArtinGaloisNeZeroPred36 (β₀ η : ℝ) (n : ℕ) (f : ℤ → ℕ) : Prop :=
  (∀ k, f k ≤ n) ∧ ∀ k, f k ≠ 0 → 0 ≤ k ∧ (k + 1) * η ≤ β₀

def sumDef_292 {N : ℕ} (β₀ η : ℝ) (f : Fin N → ℤ → ℕ) : ℝ :=
  η * ∑ k ∈ Finset.Ico 0 (artinGaloisDef_898 β₀ η), (∑ t, (f t k : ℝ)) / N

def IsArtinGaloisExistsPred488 : Prop :=
  ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) →
    ∃ (N M : ℕ) (f : Fin N → ℤ → ℕ), 1 ≤ N ∧ 1 ≤ M ∧ ((N * n * M : ℕ) : ℝ) ≤ x ^ a' ∧
      (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (f t)) ∧ c₁ * n ≤ sumDef_292 β₀ η f ∧
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ x ^ 3 →
      ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h : ℝ), ConvexMeasureNs30 c B x sc h →
      ∀ J : ∀ α : Fin N × Fin n × Fin M,
          w.ConvexMeasureNs1206 sc ((fun _ => q) α) (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) h η),
        w.CoreArithmeticNs3442 J (x ^ a')
          (h * (∑ α : Fin N × Fin n × Fin M,
              AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f α.1 k - α.2.1) η n 0 (artinGaloisDef_898 β₀ η)) * Real.log q +
            (N * n * M : ℕ) * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

section Field

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def IsAbsPropPred20 {K B : ℕ} (g : Fin K → ℤ → ℕ) (g' : Fin B → Bool → ℤ → ℕ) (τ : L ≃ₐ[ℚ] L) :
    Fin K ⊕ Fin B → (L ≃ₐ[ℚ] L) → ℤ → ℕ
  | .inl t, τ' => if τ' = τ then g t else fun _ => 0
  | .inr t, τ' => g' t (decide (τ' = τ))

def IsArtinGaloisExistsPred274 : Prop :=
  ∀ w₀ : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 100 → ∃ c₁ C : ℝ, 0 < c₁ ∧ ∀ ϑ δ : ℝ, 0 < ϑ → 0 < δ → ∀ A : ℝ,
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ a : ℝ, ∃ (a' : ℝ) (c : ℕ), ∀ B : ℝ, ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ x ^ (-h₀) → ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∃ (K IsCoreArithmeticEqPred2670 : ℕ) (g : Fin K → ℤ → ℕ) (g' : Fin IsCoreArithmeticEqPred2670 → Bool → ℤ → ℕ), 1 ≤ K ∧ (IsCoreArithmeticEqPred2670 : ℝ) ≤ C * K ∧
      ((K + IsCoreArithmeticEqPred2670 : ℕ) : ℝ) ≤ x ^ a' ∧ (∀ t, IsArtinGaloisNeZeroPred36 β₀ η n (g t)) ∧ (∀ t b, IsArtinGaloisNeZeroPred36 β₀ η n (g' t b)) ∧
      c₁ * n ≤ sumDef_292 β₀ η g ∧
      ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L), w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs →
      ∀ (sc : CoreArithmeticNs3364) (h : ℝ), GaloisStruct6 w c B x sc h → ∀ τ : L ≃ₐ[ℚ] L,
      ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
      ∀ J : ∀ ν : Fin K ⊕ Fin IsCoreArithmeticEqPred2670,
          w.PolynomialRingsNs1196 sc ((fun _ => q) ν) fun τ' => AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L g g' τ ν τ')) h η,
        ArtinGaloisNs408 w J (x ^ a')
          (h * (∑ ν : Fin K ⊕ Fin IsCoreArithmeticEqPred2670, ∑ τ' : L ≃ₐ[ℚ] L,
              AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsAbsPropPred20 L g g' τ ν τ')) η n 0 (artinGaloisDef_898 β₀ η)) * Real.log q +
            K * h * n ^ 2 * (C * Real.log n + δ * Real.log x))
          (x ^ (-A))

end Field

section h_step_hyp_9820

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

def IsArtinGaloisLePred98 (K s : ℕ) (ψ : ℕ → ℕ) : ℤ → ℕ := fun i =>
  if 0 ≤ i ∧ i + s + 1 ≤ K then ψ ((K : ℤ) - 1 - s - i).toNat else 0

open Classical in
def artinGaloisDef_1222 {N I : ℕ} (η : ℝ) (core_arithmetic_eq_lem_17920 : Fin N → Fin I) (start : Fin N → ℕ)
    (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ) (b : Fin I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ u =>
  ∑ ν ∈ Finset.univ.filter (fun ν => core_arithmetic_eq_lem_17920 ν = b), coreArithmeticDef_2130 η (fun j => (ψ ν τ j : ℝ)) (start ν) u

open Classical in
def IsLogExistsPred38 : Prop :=
  ∀ w₀ : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L, ∀ β₀ : ℝ, 0 < β₀ → β₀ ≤ 1 / 10 →
    ∃ (K₀ : ℕ) (C A : ℝ), ∀ a : ℝ, ∃ c : ℕ, ∀ B : ℝ, ∃ x₀ : ℝ,
    ∀ x : ℝ, x₀ ≤ x → ∀ η : ℝ, x ^ (-a) ≤ η → η ≤ 1 / 50 → ∀ K : ℕ, (K : ℝ) * η = Real.log x →
    ∀ (w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L), w.toConvexMeasureReductionNs = w₀.toConvexMeasureReductionNs → ∀ (sc : CoreArithmeticNs3364) (h : ℝ), GaloisStruct6 w c B x sc h →
    ∀ (q : ℕ) [NeZero q], x ^ 2 ≤ Real.log q → Real.log q ≤ 2 * x ^ 2 →
    ∀ (N I : ℕ) (core_arithmetic_eq_lem_17920 : Fin N → Fin I), (N : ℝ) ≤ x ^ a → (I : ℝ) ≤ x ^ a →
      (∀ b, ((Finset.univ.filter fun ν => core_arithmetic_eq_lem_17920 ν = b).card : ℝ) ≤ x) →
    ∀ (start num : Fin N → ℕ) (ψ : Fin N → (L ≃ₐ[ℚ] L) → ℕ → ℕ),
      (∀ ν τ j, ψ ν τ j ≤ num ν) → (∀ ν, (num ν : ℝ) ≤ x) →
      (∀ ν τ (j : ℕ), β₀ < ((j : ℝ) + 1) * η → ψ ν τ j = 0) →
      (∀ ν, (start ν : ℝ) * η + β₀ ≤ Real.log x) →
      (∀ ν ν', ν ≠ ν' → core_arithmetic_eq_lem_17920 ν = core_arithmetic_eq_lem_17920 ν' → ∀ τ, (∃ j, ψ ν τ j ≠ 0) → (∃ j, ψ ν' τ j ≠ 0) →
        (start ν : ℝ) * η + β₀ < start ν' * η ∨ (start ν' : ℝ) * η + β₀ < start ν * η) →
    ∀ D : ℝ, ∀ J : ∀ ν : Fin N, w.PolynomialRingsNs1196 sc ((fun _ => q) ν) fun τ' =>
        AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsArtinGaloisLePred98 K (start ν) (ψ ν τ'))) h η,
      ArtinGaloisNs408 w J (x ^ a) D (x ^ (-A)) →
      ∑ b, IsLogPrimeSumLtPred2 (idealDiscrPrimeDef L) K₀ (Real.log x) (artinGaloisDef_1222 L η core_arithmetic_eq_lem_17920 start ψ b) ≤
        D / (h * x) - Real.log q * ∑ b, sumIntegralDef_10 (Real.log x) (artinGaloisDef_1222 L η core_arithmetic_eq_lem_17920 start ψ b) +
          ∑ b, (sumIntegralDef_10 (Real.log x) (artinGaloisDef_1222 L η core_arithmetic_eq_lem_17920 start ψ b) *
              mass_2 (Real.log x) (artinGaloisDef_1222 L η core_arithmetic_eq_lem_17920 start ψ b) / Fintype.card (L ≃ₐ[ℚ] L) +
            Real.log x ^ 2 * sumIntegralDef_10 (Real.log x) (artinGaloisDef_1222 L η core_arithmetic_eq_lem_17920 start ψ b)) +
          C * ∑ ν, (num ν : ℝ) ^ 2 * Real.exp (-((start ν : ℝ) * η)) + I / Real.sqrt x

end h_step_hyp_9820

end ArtinDedekindLSeries
