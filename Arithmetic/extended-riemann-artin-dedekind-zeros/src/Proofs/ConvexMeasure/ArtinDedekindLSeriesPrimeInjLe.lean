module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesZmodEq428
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeInjLePart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem prime_inj_le_lem_4 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (ch : Finset σ) (q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (CoreArithmeticNs3504 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
      (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)), MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X'))
          (w.core_arithmetic_eq_lem_2 N (expDef_66 sc g) Ω (Q j) (A j) (zmodZmodDef_180 ch X₁ E X')) -
        ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 ≤
      w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X'))
        ((expDef_66 sc g).toNNReal • w.zmodDef_34 ch X₁ E) := by
  obtain ⟨c1, h1⟩ := prime_inj_le_lem_2 hH
  obtain ⟨c2, h2⟩ := prime_inj_le_lem_6 hH
  refine ⟨max c1 c2, ?_⟩
  intro c' hc' w hw sc g S z hm σ _ _ N a q Ω _ hfr J ch q' CoreArithmeticNs3504 _ _ m Q A hQ h_step_hyp_55370 hA h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU j
  have e1 := h1 c' (le_trans (le_max_left _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' CoreArithmeticNs3504 m Q A hQ h_step_hyp_55370 hA
    h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU j
  have e2 := h2 c' (le_trans (le_max_right _ _) hc') w hw sc g S z hm σ N a q Ω hfr J ch q' CoreArithmeticNs3504 m Q A hQ h_step_hyp_55370 hA
    h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU j
  have hsplit : ((Fintype.card σ * N : ℕ) : ℝ) * g.β / S ^ 2 =
      ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) + ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) := by ring
  rw [hsplit]
  linarith

end ArtinDedekindLSeries
