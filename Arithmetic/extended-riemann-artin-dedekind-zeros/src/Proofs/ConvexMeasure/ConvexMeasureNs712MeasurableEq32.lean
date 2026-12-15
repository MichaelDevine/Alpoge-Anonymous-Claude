module

public import Proofs.ArtinGalois.ArtinGaloisNs38PrimeZmod52
public import Proofs.ArtinGalois.ArtinGaloisNs38Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340.ConvexMeasureNs712
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs38

theorem measurable_eq_lem_32 (P : AbelianHeightsNs136) (h η : ℝ) (j : ℕ) : Measurable (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j) := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594
  refine Measurable.ite (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))) ?_ measurable_const
  exact (measurable_from_top (f := fun z : ℤ => P j (z - 1))).comp
    (Int.measurable_ceil.comp ((Real.measurable_log.comp (measurable_id.div_const h)).div_const η))

theorem convex_measure_le_lem_3162 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem convex_measure_le_lem_2838 (g : ℤ → ℕ) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η (j + 1) μ ≤ AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> first | omega | simp

theorem convex_measure_eq_zero_lem_372 (g : ℤ → ℕ) (h η : ℝ) {j : ℕ} (hj : ∀ t, g t ≤ j) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ = 0 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs with h1 h2
  · exact absurd h2 (not_lt.2 (hj _))
  · rfl
  · rfl

theorem convex_measure_prop_lem_76 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    sumDef_150 (n := n) f h η t j μ = ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f t k - k') h η j μ := by
  simp [sumDef_150, Finset.sum_apply]

theorem artin_galois_prop_lem_620 {N n : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) (t : Fin N) (j : ℕ) (μ : ℝ) :
    sumDef_150 (n := n) f h η t j μ ≤ n := by
  rw [convex_measure_prop_lem_76]
  calc ∑ k' : Fin n, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun k => f t k - k') h η j μ
      ≤ ∑ h_step_hyp_47710 : Fin n, (1 : ℝ≥0) := Finset.sum_le_sum fun _ _ => convex_measure_le_lem_3162 _ _ _ _ _
    _ = n := by simp

theorem convex_measure_le_lem_2588 {N n M k : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (β : Fin N × Fin n × Fin M) (h_le_hyp_860 : IsArtinGaloisNeZeroPred36 β₀ η k (f β.1)) (hβ₀ : β₀ ≤ 1 / 100) (j : ℕ) (μ : ℝ)
    (coeff_ne_zero_of_val_lem : artinGaloisDef_1354 f h η β j μ ≠ 0) : 0 < μ ∧ μ ≤ 3 * h := by
  unfold artinGaloisDef_1354 AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22 at coeff_ne_zero_of_val_lem
  split_ifs at coeff_ne_zero_of_val_lem with hμ hj
  · refine ⟨hμ, ?_⟩
    have hft : f β.1 (⌈Real.log (μ / h) / η⌉ - 1) ≠ 0 := by
      dsimp only at hj
      omega
    have h1 := (h_le_hyp_860.2 _ hft).2
    have h2 : Real.log (μ / h) / η ≤ ((⌈Real.log (μ / h) / η⌉ - 1 : ℤ) : ℝ) + 1 := by
      have := Int.le_ceil (Real.log (μ / h) / η)
      push_cast
      linarith
    have h3 : Real.log (μ / h) ≤ 1 / 100 := by
      rw [div_le_iff₀ hη] at h2
      linarith
    have h4 := Real.one_sub_inv_le_log_of_pos (div_pos hμ hh)
    rw [inv_div] at h4
    have core_arithmetic_eq_lem_23628 : 99 / 100 ≤ h / μ := by linarith
    rw [le_div_iff₀ hμ] at core_arithmetic_eq_lem_23628
    linarith
  · simp at coeff_ne_zero_of_val_lem
  · simp at coeff_ne_zero_of_val_lem

theorem artin_galois_le_lem_1734 (r : ℕ) (i : Fin (r + 1)) {h μ : ℝ} (hh : 0 < h) (hμ : 0 < μ) (h_step_hyp_31348 : μ ≤ 3 * h) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  have hi : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hc1 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hc0 : 0 ≤ 2 * μ / (3 * h) := by positivity
  unfold ArtinDedekindLSeries.ConvexMeasureNs188.rho
  push_cast
  nlinarith [mul_nonneg (sub_nonneg.2 hc0) (sub_nonneg.2 matrix_linear_eq_zero_lem_1390),
    mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hi)]

theorem convex_measure_prop_of_prime_lem_20 {ω : ConvexMeasureNs10} {n k N M r : ℕ} {f : Fin N → ℤ → ℕ} {β₀ h η : ℝ} (hW : AnalyticZeroFree.IsConvexMeasureIffPred8)
    (hw : ConvexMeasureNs1968 ω n k f β₀ h η) (hk : 1 ≤ k) (hr : r = 50 * k) {P : Nat.Primes} (hP : P ∈ ω.S)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) :
    ConvexMeasureNs1910 n (artinGaloisDef_1022 (n := k) f h η r h β i) ∧ ∀ m μ, (artinGaloisDef_1022 (n := k) f h η r h β i m μ : ℝ) ≤ 51 * k := by
  obtain ⟨hh, hη, -, matrix_linear_eq_lem_14132, h_le_hyp_860, hβ₀, -, -⟩ := hw
  have hb1 : ∀ j μ, artinGaloisDef_1354 f h η β j μ ≤ 1 := fun j μ => convex_measure_le_lem_3162 _ _ _ _ _
  have hbound : ∀ m μ, artinGaloisDef_1022 (n := k) f h η r h β i m μ ≤ ((51 * k : ℕ) : ℝ≥0) := by
    intro m μ
    unfold artinGaloisDef_1022 zmodDef_240
    have hc := artin_galois_prop_lem_620 (n := k) f h η β.1 m μ
    have hcb : ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal * artinGaloisDef_1354 f h η β m μ ≤
        (r : ℝ≥0) := by
      by_cases hz : artinGaloisDef_1354 f h η β m μ = 0
      · simp [hz]
      · obtain ⟨hμ, h_step_hyp_31348⟩ := convex_measure_le_lem_2588 hh hη β (h_le_hyp_860 β.1) hβ₀ m μ hz
        calc _ ≤ (r : ℝ≥0) * 1 := mul_le_mul' (artin_galois_le_lem_1734 r i hh hμ h_step_hyp_31348) (hb1 m μ)
          _ = r := mul_one _
    calc _ ≤ (k : ℝ≥0) + (r : ℝ≥0) := add_le_add hc hcb
      _ = ((51 * k : ℕ) : ℝ≥0) := by rw [hr]; push_cast; ring
  refine ⟨⟨fun m => ?_, ⟨_, hbound⟩, fun m μ => ?_, fun m hm => ?_⟩, fun m μ => ?_⟩
  · unfold artinGaloisDef_1022 zmodDef_240
    have abs_eq_lem_1044 : Measurable (sumDef_150 (n := k) f h η β.1 m) := by
      have : sumDef_150 (n := k) f h η β.1 m =
          fun μ => ∑ k' : Fin k, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun t => f β.1 t - k') h η m μ := by
        funext μ
        exact convex_measure_prop_lem_76 _ _ _ _ _ _
      rw [this]
      exact Finset.measurable_sum _ fun _ _ => measurable_eq_lem_32 _ _ _ _
    have artin_galois_exists_lem_376 : Measurable (artinGaloisDef_1354 f h η β m) := measurable_eq_lem_32 _ _ _ _
    have matrix_linear_eq_lem_10524 : Measurable fun μ : ℝ =>
        ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ArtinDedekindLSeries.ConvexMeasureNs188.rho r i).toNNReal :=
      (measurable_const.add ((measurable_const.sub
        ((measurable_const.mul measurable_id).div_const _)).mul_const _)).real_toNNReal
    exact abs_eq_lem_1044.add (matrix_linear_eq_lem_10524.mul artin_galois_exists_lem_376)
  · unfold artinGaloisDef_1022 zmodDef_240
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (convex_measure_le_lem_2838 _ _ _ _ _) (zero_le))
    rw [convex_measure_prop_lem_76, convex_measure_prop_lem_76]
    exact Finset.sum_le_sum fun _ _ => convex_measure_le_lem_2838 _ _ _ _ _
  · funext μ
    unfold artinGaloisDef_1022 zmodDef_240
    have hz : ∀ c : ℕ, ∀ t, f β.1 t - c ≤ m := fun c t =>
      le_trans (Nat.sub_le _ _) (le_trans ((h_le_hyp_860 β.1).1 t) (le_trans matrix_linear_eq_lem_14132 hm))
    have polynomial_rings_eq_lem_496 : artinGaloisDef_1354 f h η β m μ = 0 := convex_measure_eq_zero_lem_372 _ _ _ (hz _) _
    have hc0 : sumDef_150 (n := k) f h η β.1 m μ = 0 := by
      rw [convex_measure_prop_lem_76]
      exact Finset.sum_eq_zero fun c _ => convex_measure_eq_zero_lem_372 _ _ _ (hz c) _
    simp [polynomial_rings_eq_lem_496, hc0]
  · have := hbound m μ
    have h' : (artinGaloisDef_1022 (n := k) f h η r h β i m μ : ℝ) ≤ ((51 * k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h'
    exact h'

theorem convex_measure_le_lem_3228 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureNs1910 n a) (D : ℕ) {Θ : ℝ} (hΘ : 0 < Θ) (α : ℕ) :
    ConvexMeasureNs1910 n (slice D Θ a α) ∧ ∀ m μ, slice D Θ a α m μ ≤ 1 := by
  obtain ⟨hm, -, hanti, witt_subspace_eq_zero_lem_174⟩ := ha
  have hle : ∀ m μ, slice D Θ a α m μ ≤ 1 := fun m μ => min_le_left _ _
  refine ⟨⟨fun m => ?_, ⟨1, hle⟩, fun m μ => ?_, fun m hm' => ?_⟩, hle⟩
  · unfold slice
    exact measurable_const.min
      (((measurable_const.mul (hm m).coe_nnreal_real).div_const Θ).sub_const _).real_toNNReal
  · unfold slice
    refine min_le_min_left _ (Real.toNNReal_le_toNNReal ?_)
    have h1 : (a (m + 1) μ : ℝ) ≤ a m μ := by exact_mod_cast hanti m μ
    have h2 : (D : ℝ) * a (m + 1) μ ≤ D * a m μ := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    have h3 := div_le_div_of_nonneg_right h2 hΘ.le
    linarith
  · funext μ
    simp [slice, witt_subspace_eq_zero_lem_174 m hm']

end ArtinDedekindLSeries.ArtinGaloisNs38.ArtinGaloisNs1340.ConvexMeasureNs712
