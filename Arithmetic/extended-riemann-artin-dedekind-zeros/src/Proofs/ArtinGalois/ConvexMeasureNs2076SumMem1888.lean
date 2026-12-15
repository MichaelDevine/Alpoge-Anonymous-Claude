module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesLogExpIff

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs446

theorem sum_mem_lem_1888 {n : ℕ} {σ : Type} (s : Finset σ) (a : σ → ℕ → ℝ → ℝ≥0) (ha : ∀ i, ConvexMeasureNs1910 n (a i)) :
    ConvexMeasureNs1910 n (∑ i ∈ s, a i) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ m μ, (∑ i ∈ s, a i) m μ = ∑ i ∈ s, a i m μ := fun m μ => by
    simp only [Finset.sum_apply]
  refine ⟨fun m => ?_, ?_, fun m μ => ?_, fun m hm => ?_⟩
  · have e : (∑ i ∈ s, a i) m = fun μ => ∑ i ∈ s, a i m μ := funext (matrix_linear_eq_of_mvpoly_poly_lem_12 m)
    rw [e]
    exact Finset.measurable_sum _ fun i _ => (ha i).1 m
  · choose B hB using fun i => (ha i).2.1
    exact ⟨∑ i ∈ s, B i, fun m μ => by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      exact Finset.sum_le_sum fun i _ => hB i m μ⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]
    exact Finset.sum_le_sum fun i _ => (ha i).2.2.1 m μ
  · funext μ
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [(ha i).2.2.2 m hm, Pi.zero_apply]

theorem artin_galois_prop_lem_2506 {g : ℤ → ℕ} {n : ℕ} {β₀ η : ℝ} (hη : 0 < η) (hle : ∀ τ, g τ ≤ n)
    (hsupp : ∀ τ, g τ ≠ 0 → 0 ≤ τ ∧ (τ + 1) * η ≤ β₀) : (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g).ConvexMeasureSitesNs2 n 0 ⌈β₀ / η⌉ := by
  refine ⟨fun τ a b hab => ?_, fun j τ => ?_, fun j τ hj => ?_, fun j τ coeff_ne_zero_of_val_lem => ?_⟩
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    split_ifs <;> first | exact le_rfl | exact zero_le_one
  · simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    exact if_neg (by have := hle τ; omega)
  · have hg : g τ ≠ 0 := by
      intro h0
      apply coeff_ne_zero_of_val_lem
      simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22, h0]
      exact if_neg (Nat.not_lt_zero _)
    obtain ⟨h0, h1⟩ := hsupp τ hg
    have h2 : ((τ : ℝ) + 1) ≤ β₀ / η := (le_div_iff₀ hη).2 h1
    have h3 : (((τ + 1 : ℤ)) : ℝ) ≤ ((⌈β₀ / η⌉ : ℤ) : ℝ) := by
      push_cast
      exact h2.trans (Int.le_ceil _)
    have h4 : τ + 1 ≤ ⌈β₀ / η⌉ := by exact_mod_cast h3
    exact ⟨h0, by omega⟩

end ArtinGaloisNs446

open ArtinGaloisNs446

theorem artin_galois_eq_zero_lem_304 {N k M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1354 f h η β j μ = 0 ∨ artinGaloisDef_1354 f h η β j μ = 1 := by
  unfold artinGaloisDef_1354 AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem log_le_lem_1288 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {ω : ConvexMeasureNs10} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : ConvexMeasureNs1968 ω n k f β₀ h η)
    {P : Nat.Primes} (hP : P ∈ ω.S) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) (coeff_ne_zero_of_val_lem : artinGaloisDef_1354 f h η β j μ ≠ 0) :
    μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 (P : ℕ) ∧ h ≤ μ ∧ μ ≤ 1.4 * h := by
  obtain ⟨hh, hη, -, -, h_le_hyp_860, hβ₀, h1, h_ne_zero_hyp_630⟩ := hw
  obtain ⟨-, hS⟩ := h_le_hyp_860 β.1
  have hμ : 0 < μ := by
    by_contra hμ
    apply coeff_ne_zero_of_val_lem
    simp [artinGaloisDef_1354, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ]
  obtain ⟨x, hx⟩ : ∃ x, x = Real.log (μ / h) / η := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = ⌈x⌉ - 1 := ⟨_, rfl⟩
  have hj : j < f β.1 τ - (β.2.1 : ℕ) := by
    by_contra hj
    apply coeff_ne_zero_of_val_lem
    simp only [artinGaloisDef_1354, AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22, if_pos hμ, ← hx, ← hτ]
    exact if_neg hj
  obtain ⟨h0, hle⟩ := hS τ (by omega)
  have hc : ((⌈x⌉ : ℤ) : ℝ) = (τ : ℝ) + 1 := by
    rw [hτ]
    push_cast
    ring
  have hxpos : 0 < x := Int.ceil_pos.1 (by omega)
  have h_le_hyp_5432 : x * η ≤ β₀ :=
    calc x * η ≤ ((⌈x⌉ : ℤ) : ℝ) * η := mul_le_mul_of_nonneg_right (Int.le_ceil x) hη.le
      _ = ((τ : ℝ) + 1) * η := by rw [hc]
      _ ≤ β₀ := hle
  have diff_on_diff_exists_lem_8 : x * η = Real.log (μ / h) := by
    rw [hx]
    exact div_mul_cancel₀ _ hη.ne'
  have hq : 0 < μ / h := div_pos hμ hh
  have h_lt_hyp_852 : 0 < Real.log (μ / h) := diff_on_diff_exists_lem_8 ▸ mul_pos hxpos hη
  have hgt : 1 < μ / h := by
    have e := Real.exp_lt_exp.2 h_lt_hyp_852
    rwa [Real.exp_zero, Real.exp_log hq] at e
  have h_step_hyp_31348 : h < μ := (one_lt_div hh).1 hgt
  have h_step_hyp_27294 : Real.log (μ / h) ≤ Real.log 1.4 := by
    have e := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 1.4 by norm_num)
    have e2 : (1 : ℝ) / 100 ≤ 1 - (1.4 : ℝ)⁻¹ := by norm_num
    linarith
  have mvpoly_poly_ideal_exists_lem_42 : μ / h ≤ 1.4 := (Real.log_le_log_iff hq (by norm_num)).1 h_step_hyp_27294
  have h_eq_hyp_8056 : μ ≤ 1.4 * h := (div_le_iff₀ hh).1 mvpoly_poly_ideal_exists_lem_42
  have h_step_hyp_40060 := h_ne_zero_hyp_630 P hP
  rw [hW.1]
  exact ⟨⟨by linarith, by linarith⟩, h_step_hyp_31348.le, h_eq_hyp_8056⟩

theorem artin_galois_prop_lem_2168 {ω : ConvexMeasureNs10} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ}
    (hw : ConvexMeasureNs1968 ω n k f β₀ h η) (β : Fin N × Fin k × Fin M) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1354 f h η β j μ + sumDef_150 (n := k) f h η β.1 (j + 1) μ ≤ sumDef_150 (n := k) f h η β.1 j μ := by
  obtain ⟨-, -, -, -, h_le_hyp_860, -⟩ := hw
  obtain ⟨hF, -⟩ := h_le_hyp_860 β.1
  have hβ := β.2.1.isLt
  by_cases hμ : 0 < μ
  · simp only [artinGaloisDef_1354, sumDef_150, Finset.sum_apply, AbelianHeightsNs136.convex_measure_eq_lem_2594, AbelianHeightsNs136.IsCoreArithmeticLtPred22, hμ, ↓reduceIte]
    generalize ⌈Real.log (μ / h) / η⌉ - 1 = τ
    have h_eq_hyp_682 := hF τ
    have split : ∀ x : Fin k, (if j < f β.1 τ - (x : ℕ) then (1 : ℝ≥0) else 0) =
        (if j + 1 < f β.1 τ - (x : ℕ) then 1 else 0) + (if f β.1 τ - (x : ℕ) = j + 1 then 1 else 0) := by
      intro x
      split_ifs <;> first | omega | simp
    rw [Finset.sum_congr rfl fun x _ => split x, Finset.sum_add_distrib, add_comm]
    refine add_le_add le_rfl ?_
    split_ifs with hj
    · have hk : f β.1 τ - j - 1 < k := by omega
      have key : (1 : ℝ≥0) = (fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
          ⟨f β.1 τ - j - 1, hk⟩ := by
        show (1 : ℝ≥0) = if f β.1 τ - (f β.1 τ - j - 1) = j + 1 then 1 else 0
        rw [if_pos (by omega)]
      exact le_trans (le_of_eq key) (Finset.single_le_sum
        (f := fun x : Fin k => if f β.1 τ - (x : ℕ) = j + 1 then (1 : ℝ≥0) else 0)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    · exact zero_le
  · simp [artinGaloisDef_1354, sumDef_150, Finset.sum_apply, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ]

theorem artin_galois_prop_lem_1652 {ω : ConvexMeasureNs10} {n k N M : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : ConvexMeasureNs1968 ω n k f β₀ h η)
    (β : Fin N × Fin k × Fin M) : ConvexMeasureNs1910 n (artinGaloisDef_1354 f h η β) := by
  obtain ⟨-, hη, -, matrix_linear_eq_lem_14132, h_le_hyp_860, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_le_hyp_860 β.1
  exact AbelianHeightsNs136.measurable_lt_lem_22 (artin_galois_prop_lem_2506 hη (fun τ => by have := hF τ; omega)
    (fun τ coeff_ne_zero_of_val_lem => hS τ (by omega))) h η

theorem artin_galois_prop_lem_1358 {ω : ConvexMeasureNs10} {n k N : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hw : ConvexMeasureNs1968 ω n k f β₀ h η)
    (t : Fin N) : ConvexMeasureNs1910 n (sumDef_150 (n := k) f h η t) := by
  obtain ⟨-, hη, -, matrix_linear_eq_lem_14132, h_le_hyp_860, -⟩ := hw
  obtain ⟨hF, hS⟩ := h_le_hyp_860 t
  exact sum_mem_lem_1888 _ _ fun k' => AbelianHeightsNs136.measurable_lt_lem_22 (artin_galois_prop_lem_2506 hη (fun τ => by have := hF τ; omega)
    (fun τ coeff_ne_zero_of_val_lem => hS τ (by omega))) h η

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs2076
