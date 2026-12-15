module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section CoreArithmeticNs3194

namespace ConvexMeasureNs1428

theorem sum_mem_lem_342 (n : ℕ) :
    (∑ i ∈ Finset.range n, (i : ℝ)) * 2 = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_mem_lem_1678 (r : ℕ) : ∑ i : Fin (r + 1), ConvexMeasureNs188.rho r i = 0 := by
  have h2 := sum_mem_lem_342 (r + 1)
  simp only [ConvexMeasureNs188.rho]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (r : ℝ) / 2 - (i : ℝ)) (r + 1),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at h2 ⊢
  linear_combination (-1 / 2 : ℝ) * h2

theorem sum_mem_lem_636 (D : ℕ) (x : ℝ) :
    ∑ α ∈ Finset.range D, min 1 (max (x - α) 0) = min (D : ℝ) (max x 0) := by
  induction D generalizing x with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    exact (min_eq_left (le_max_right _ _)).symm
  | succ D ih =>
    have e : ∀ α ∈ Finset.range D,
        min 1 (max (x - ((α + 1 : ℕ) : ℝ)) 0) = min 1 (max (x - 1 - α) 0) := by
      intro α _
      congr 2
      push_cast
      ring
    rw [Finset.sum_range_succ', Finset.sum_congr rfl e, ih]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    push_cast
    simp only [sub_zero, min_def, max_def]
    split_ifs <;> linarith

def absDef_114 (h η : ℝ) (k : ℤ) : Set ℝ := Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))

theorem exp_iff_lem_10 {h η μ : ℝ} (hh : 0 < h) (hη : 0 < η) (hμ : 0 < μ) (k : ℤ) :
    μ ∈ absDef_114 h η k ↔ ⌈Real.log (μ / h) / η⌉ = k + 1 := by
  have hq : 0 < μ / h := div_pos hμ hh
  rw [absDef_114, Set.mem_Ioc, Int.ceil_eq_iff, lt_div_iff₀ hη, div_le_iff₀ hη, Real.lt_log_iff_exp_lt hq,
    Real.log_le_iff_le_exp hq, lt_div_iff₀ hh, div_le_iff₀ hh]
  push_cast
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by simpa [mul_comm] using h1, by simpa [mul_comm] using h2⟩

theorem sum_mem_of_exp_lem (P : AbelianHeightsNs136) {h η β₀ μ : ℝ} (hh : 0 < h) (hη : 0 < η) (j : ℕ)
    (hμ : μ ∈ Set.Ioc h (h * Real.exp β₀)) :
    (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η j μ : ℝ) / h =
      ∑ k ∈ Finset.Ico 0 ⌈β₀ / η⌉, (absDef_114 h η k).indicator (fun _ => (P j k : ℝ) / h) μ := by
  obtain ⟨hμ1, h_le_hyp_15306⟩ := hμ
  have hμ0 : 0 < μ := hh.trans hμ1
  have hq : 0 < μ / h := div_pos hμ0 hh
  have diff_on_diff_exists_lem_8 : 0 < Real.log (μ / h) := Real.log_pos ((one_lt_div hh).mpr hμ1)
  have h_log_hyp_354 : Real.log (μ / h) ≤ β₀ := by
    rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hh, mul_comm]; exact h_le_hyp_15306
  set k₀ : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk₀
  have hmem : μ ∈ absDef_114 h η k₀ := by rw [exp_iff_lem_10 hh hη hμ0]; ring
  have h_mem_hyp_4366 : k₀ ∈ Finset.Ico 0 ⌈β₀ / η⌉ := by
    rw [Finset.mem_Ico]
    constructor
    · have : 0 < ⌈Real.log (μ / h) / η⌉ := Int.ceil_pos.mpr (div_pos diff_on_diff_exists_lem_8 hη)
      omega
    · have : ⌈Real.log (μ / h) / η⌉ ≤ ⌈β₀ / η⌉ :=
        Int.ceil_le_ceil (div_le_div_of_nonneg_right h_log_hyp_354 hη.le)
      omega
  rw [Finset.sum_eq_single k₀, Set.indicator_of_mem hmem]
  · simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, if_pos hμ0, hk₀]
  · intro k _ hk
    apply Set.indicator_of_notMem
    rw [exp_iff_lem_10 hh hη hμ0]
    omega
  · intro h'; exact absurd h_mem_hyp_4366 h'

theorem abs_eq_lem_1242 {h η β₀ : ℝ} (hh : 0 < h) (hη : 0 < η) (k : ℤ) (hk : 0 ≤ k)
    (abs_eq_lem_1206 : (k + 1) * η ≤ β₀) (c : ℝ) :
    ∫ μ in Set.Ioc h (h * Real.exp β₀), (absDef_114 h η k).indicator (fun _ => c) μ =
      c * (h * Real.exp ((k + 1) * η) - h * Real.exp (k * η)) := by
  have hsub : absDef_114 h η k ⊆ Set.Ioc h (h * Real.exp β₀) := by
    apply Set.Ioc_subset_Ioc
    · have : (1 : ℝ) ≤ Real.exp (k * η) :=
        Real.one_le_exp (mul_nonneg (by exact_mod_cast hk) hη.le)
      nlinarith
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr abs_eq_lem_1206) hh.le
  have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
  rw [integral_indicator (by exact measurableSet_Ioc), Measure.restrict_restrict (by exact measurableSet_Ioc),
    Set.inter_eq_left.mpr hsub, setIntegral_const, absDef_114, Real.volume_real_Ioc,
    max_eq_left (sub_nonneg.mpr hle), smul_eq_mul, mul_comm]

end ConvexMeasureNs1428

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem convex_measure_prop_of_sum_lem_6 (r : ℕ) (hh : 0 < h) (β : Fin N × Fin k × Fin M)
    (hsupp : ∀ j μ, artinGaloisDef_1354 f h η β j μ ≠ 0 → μ ≤ 3 * h) (j : ℕ) (μ : ℝ) :
    ∑ i : Fin (r + 1), artinGaloisDef_1022 (n := k) f h η r h β i j μ = ∑ i : Fin (r + 1), CoreArithmeticNs1442 (n := k) f h η r β i j μ := by
  by_cases hb : artinGaloisDef_1354 f h η β j μ = 0
  · simp [artinGaloisDef_1022, CoreArithmeticNs1442, zmodDef_240, coreArithmeticDef_1914, hb]
  have hμ0 : 0 < μ := by
    by_contra hμ
    exact hb (by simp [artinGaloisDef_1354, AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ])
  have h_lt_hyp_974 := hsupp j μ hb
  have core_arithmetic_eq_lem_1284 : 0 ≤ 2 * μ / (3 * h) := by positivity
  have polynomial_rings_eq_lem_2624 : 2 * μ / (3 * h) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hnn : ∀ i : Fin (r + 1), (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal : ℝ) =
      (r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i := by
    intro i
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    apply Real.coe_toNNReal
    simp only [ConvexMeasureNs188.rho]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 - 2 * μ / (3 * h) by linarith) (sub_nonneg.mpr hi),
      mul_nonneg core_arithmetic_eq_lem_1284 matrix_linear_eq_zero_lem_1390]
  have hsub : ∀ i : Fin (r + 1), (((r - (i : ℕ) : ℕ) : ℝ)) = (r : ℝ) - i := fun i => by
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp i.isLt)]
  have e1 : ∀ i : Fin (r + 1), (r : ℝ) - i = (r : ℝ) / 2 + ConvexMeasureNs188.rho r i := fun i => by
    simp only [ConvexMeasureNs188.rho]; ring
  apply NNReal.eq
  simp only [artinGaloisDef_1022, CoreArithmeticNs1442, zmodDef_240, coreArithmeticDef_1914, NNReal.coe_sum, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, hnn,
    hsub, e1]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, add_comm]
  congr 1
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, ConvexMeasureNs1428.sum_mem_lem_1678,
    zero_mul, mul_zero]

theorem sum_mem_lem_274 {D : ℕ} {Θ : ℝ} (hΘ : 0 < Θ) (a : ℕ → ℝ → ℝ≥0) (j : ℕ) (μ : ℝ) (ha : (a j μ : ℝ) ≤ Θ) :
    ∑ α ∈ Finset.range D, (slice D Θ a α j μ : ℝ) = D * a j μ / Θ := by
  have hx0 : 0 ≤ (D : ℝ) * a j μ / Θ := by positivity
  have hxD : (D : ℝ) * a j μ / Θ ≤ D := by
    rw [div_le_iff₀ hΘ]; exact mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D)
  have e : ∀ α ∈ Finset.range D,
      ((slice D Θ a α j μ : ℝ≥0) : ℝ) = min 1 (max ((D : ℝ) * a j μ / Θ - α) 0) := by
    intro α _
    simp only [slice, NNReal.coe_min, NNReal.coe_one, Real.coe_toNNReal']
  rw [Finset.sum_congr rfl e, ConvexMeasureNs1428.sum_mem_lem_636, max_eq_left hx0, min_eq_right hxD]

theorem convex_measure_eq_lem_502 (P : AbelianHeightsNs136) (hh : 0 < h) (hη : 0 < η) (hβ₀ : 0 < β₀) (n : ℕ)
    (hP : ∀ j k', P j k' ≠ 0 → 0 ≤ k' ∧ (k' + 1) * η ≤ β₀) :
    expSumIntegralDef (AbelianHeightsNs136.convex_measure_eq_lem_2594 P h η) h β₀ n = AbelianHeightsNs136.wt P η n 0 (artinGaloisDef_898 β₀ η) := by
  unfold expSumIntegralDef AbelianHeightsNs136.wt artinGaloisDef_898
  refine Finset.sum_congr rfl fun j _ => ?_
  have hint : ∀ k ∈ Finset.Ico (0 : ℤ) ⌈β₀ / η⌉,
      Integrable ((ConvexMeasureNs1428.absDef_114 h η k).indicator fun _ => (P j k : ℝ) / h)
        (volume.restrict (Set.Ioc h (h * Real.exp β₀))) := fun k _ =>
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).indicator
      (by exact measurableSet_Ioc)
  rw [setIntegral_congr_fun (by exact measurableSet_Ioc) fun μ hμ =>
      ConvexMeasureNs1428.sum_mem_of_exp_lem P hh hη j hμ, integral_finset_sum _ hint]
  refine Finset.sum_congr rfl fun k' _ => ?_
  by_cases hk : P j k' = 0
  · simp [hk]
  obtain ⟨core_arithmetic_exists_lem_758, abs_eq_lem_1206⟩ := hP j k' hk
  have h_step_hyp_8338 : ((k' : ℝ) + 1) * η ≤ β₀ := by exact_mod_cast abs_eq_lem_1206
  rw [ConvexMeasureNs1428.abs_eq_lem_1242 hh hη k' core_arithmetic_exists_lem_758 h_step_hyp_8338]
  field_simp

end CoreArithmeticNs3194

end ArtinDedekindLSeries.ArtinGaloisNs38
