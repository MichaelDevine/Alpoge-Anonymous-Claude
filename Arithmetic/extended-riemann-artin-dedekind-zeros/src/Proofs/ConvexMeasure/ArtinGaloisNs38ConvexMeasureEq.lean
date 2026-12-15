module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem convex_measure_eq_lem_626 (P : AbelianHeightsNs136) {h : ℝ} (hh : 0 < h) (η : ℝ) (j : ℕ) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j μ = AbelianHeightsNs136.convex_measure_eq_lem_2594 P 1 η j (μ / h) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  rw [div_one]
  by_cases hμ : 0 < μ
  · simp only [hμ, div_pos hμ hh, ↓reduceIte]
  · have hμ' : ¬ 0 < μ / h := fun h' => hμ (by
      have := mul_pos h' hh
      rwa [div_mul_cancel₀ _ hh.ne'] at this)
    simp only [hμ, hμ', ↓reduceIte]

theorem convex_measure_prop_lem_1768 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h : ℝ} (hh : 0 < h) (η : ℝ) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1022 (n := k) f h η r h β i j μ = artinGaloisDef_1022 (n := k) f 1 η r 1 β i j (μ / h) := by
  have e : 2 * (μ / h) / (3 * 1) = 2 * μ / (3 * h) := by
    field_simp
  simp only [artinGaloisDef_1022, zmodDef_240, artinGaloisDef_1354, sumDef_150, Finset.sum_apply, convex_measure_eq_lem_626 _ hh, e]

theorem convex_measure_eq_lem_2342 (t : ℕ → ℝ → ℝ≥0) {h : ℝ} (hh : 0 < h) (η : ℝ) (m : ℕ) :
    IsExpCardLePred (fun j μ => t j (μ / h)) h η m = IsExpCardLePred t 1 η m := by
  classical
  funext k'
  unfold IsExpCardLePred
  congr 1
  apply Finset.filter_congr
  intro j _
  constructor
  · intro H ν h1 h2
    have := H (h * ν) (by rw [one_mul] at h1; exact mul_lt_mul_of_pos_left h1 hh)
      (by rw [one_mul] at h2; exact mul_le_mul_of_nonneg_left h2 hh.le)
    dsimp only at this
    rwa [mul_div_cancel_left₀ _ hh.ne'] at this
  · intro H μ h1 h2
    apply H
    · rw [one_mul, lt_div_iff₀ hh, mul_comm]; exact h1
    · rw [one_mul, div_le_iff₀ hh, mul_comm]; exact h2

end ArtinDedekindLSeries.ArtinGaloisNs38
