module

public import Proofs.ArtinGalois.ArtinGaloisNs38Slice
public import Proofs.ConvexMeasure.ConvexMeasureNs974LogExpLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1836

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ArtinGaloisNs38 ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs974

section CoreArithmeticNs1118

variable {N k M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ h η : ℝ}

theorem convex_measure_prop_lem_1094 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (j : ℕ) (μ : ℝ) :
    artinGaloisDef_1022 (n := k) f h η r h β i j μ = sumDef_150 (n := k) f h η β.1 j μ +
      ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal * artinGaloisDef_1354 f h η β j μ := rfl

theorem convex_measure_prop_lem_76 (t : Fin N) (j : ℕ) (μ : ℝ) :
    sumDef_150 (n := k) f h η t j μ = ∑ k' : Fin k, AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 fun K => f t K - k') h η j μ := by
  simp [sumDef_150, Finset.sum_apply]

theorem convex_measure_le_lem_2486 (g : ℤ → ℕ) {j' j : ℕ} (h_step_hyp_38906 : j' ≤ j) (μ : ℝ) :
    AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j' μ := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num

theorem convex_measure_le_lem_1370 (g : ℤ → ℕ) (j : ℕ) (μ : ℝ) : AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 g) h η j μ ≤ 1 := by
  unfold AbelianHeightsNs136.convex_measure_eq_lem_2594 AbelianHeightsNs136.IsCoreArithmeticLtPred22
  split_ifs <;> simp

theorem convex_measure_prop_lem_1470 {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j' j : ℕ} (h_step_hyp_38906 : j' ≤ j) (μ : ℝ) :
    artinGaloisDef_1022 (n := k) f h η r h β i j μ ≤ artinGaloisDef_1022 (n := k) f h η r h β i j' μ := by
  rw [convex_measure_prop_lem_1094, convex_measure_prop_lem_1094, convex_measure_prop_lem_76, convex_measure_prop_lem_76]
  exact add_le_add (Finset.sum_le_sum fun k' _ => convex_measure_le_lem_2486 _ h_step_hyp_38906 μ)
    (mul_le_mul_of_nonneg_left (convex_measure_le_lem_2486 _ h_step_hyp_38906 μ) (by positivity))

theorem matrix_det_sum_ne_zero_lem_4 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) {r : ℕ} (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {j : ℕ} {μ : ℝ} (coeff_ne_zero_of_val_lem : artinGaloisDef_1022 (n := k) f h η r h β i j μ ≠ 0) :
    0 < μ ∧ j < k ∧ 0 ≤ IsLogExpLePred8 h η μ ∧ (IsLogExpLePred8 h η μ + 1) * η ≤ β₀ := by
  by_cases hμ : 0 < μ
  · by_cases hj : j < f β.1 (IsLogExpLePred8 h η μ)
    · have hw := h_le_hyp_860 β.1
      have hf : f β.1 (IsLogExpLePred8 h η μ) ≠ 0 := by omega
      exact ⟨hμ, lt_of_lt_of_le hj (hw.1 _), (hw.2 _ hf).1, (hw.2 _ hf).2⟩
    · exfalso
      apply coeff_ne_zero_of_val_lem
      have hz : ∀ c : ℕ, ¬ j < f β.1 (IsLogExpLePred8 h η μ) - c := fun c hc => hj (lt_of_lt_of_le hc (Nat.sub_le _ _))
      rw [convex_measure_prop_lem_1094, convex_measure_prop_lem_76]
      simp only [artinGaloisDef_1354, exp_iff_lem_2 hμ, AbelianHeightsNs136.IsCoreArithmeticLtPred22, hz, if_false, Finset.sum_const_zero, mul_zero, add_zero]
  · exfalso
    apply coeff_ne_zero_of_val_lem
    rw [convex_measure_prop_lem_1094, convex_measure_prop_lem_76]
    simp [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ, artinGaloisDef_1354]

theorem abs_prop_lem_58 (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h) (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {D : ℕ} (h_eq_hyp_2760 : η ≤ 1 / D) (j : ℕ) {μ μ' : ℝ}
    (hμ : 0 < μ) (hμ' : 0 < μ') (hK : IsLogExpLePred8 h η μ' = IsLogExpLePred8 h η μ) (hK0 : 0 ≤ IsLogExpLePred8 h η μ)
    (h_step_hyp_7152 : (IsLogExpLePred8 h η μ + 1) * η ≤ β₀) :
    |(D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k)| ≤ 3 / 5 := by
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast hk
  have core_arithmetic_eq_of_poly_nat_deg_lem : sumDef_150 (n := k) f h η β.1 j μ' = sumDef_150 (n := k) f h η β.1 j μ := by
    rw [convex_measure_prop_lem_76, convex_measure_prop_lem_76]
    simp only [exp_iff_lem_2 hμ, exp_iff_lem_2 hμ', hK]
  have hb_eq : artinGaloisDef_1354 f h η β j μ' = artinGaloisDef_1354 f h η β j μ := by
    simp only [artinGaloisDef_1354, exp_iff_lem_2 hμ, exp_iff_lem_2 hμ', hK]
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (artinGaloisDef_1354 f h η β j μ : ℝ) := NNReal.coe_nonneg _
  have hb1 : (artinGaloisDef_1354 f h η β j μ : ℝ) ≤ 1 := by exact_mod_cast convex_measure_le_lem_1370 _ j μ
  have hdiff : (artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) - artinGaloisDef_1022 (n := k) f h η r h β i j μ =
      ((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal : ℝ)) * (artinGaloisDef_1354 f h η β j μ : ℝ) := by
    rw [convex_measure_prop_lem_1094, convex_measure_prop_lem_1094, core_arithmetic_eq_of_poly_nat_deg_lem, hb_eq]
    push_cast
    ring
  have hmem := exp_le_lem_186 hh hη hμ
  have h_mem_hyp_2002 := exp_le_lem_186 hh hη hμ'
  rw [hK] at h_mem_hyp_2002
  have h_le_hyp_4364 : (0 : ℝ) ≤ (IsLogExpLePred8 h η μ : ℝ) := by exact_mod_cast hK0
  have h_step_hyp_1354 : |μ' - μ| ≤ h * Real.exp ((IsLogExpLePred8 h η μ + 1) * η) - h * Real.exp (IsLogExpLePred8 h η μ * η) := by
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2, h_mem_hyp_2002.1, h_mem_hyp_2002.2]
  have h_le_hyp_5230 : η ≤ β₀ := by nlinarith
  have h_le_hyp_7728 : (IsLogExpLePred8 h η μ : ℝ) * η ≤ β₀ := by nlinarith
  have he1 : Real.exp η - 1 ≤ 2 * η := by
    have := Real.abs_exp_sub_one_le (x := η) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_pos hη] at this
    exact (le_abs_self _).trans this
  have h_exp_le_hyp_84 : Real.exp β₀ ≤ 1 + 2 * β₀ := by
    have := Real.abs_exp_sub_one_le (x := β₀) (by rw [abs_le]; constructor <;> linarith)
    rw [abs_of_nonneg (show (0 : ℝ) ≤ β₀ by linarith)] at this
    linarith [(le_abs_self (Real.exp β₀ - 1)).trans this]
  have h_le_hyp_2834 : Real.exp (IsLogExpLePred8 h η μ * η) ≤ Real.exp β₀ := Real.exp_le_exp.2 h_le_hyp_7728
  have h_eq_hyp_7156 : h * Real.exp ((IsLogExpLePred8 h η μ + 1) * η) - h * Real.exp (IsLogExpLePred8 h η μ * η) ≤
      h * (1 + 2 * β₀) * (2 * η) := by
    have hsplit : Real.exp ((IsLogExpLePred8 h η μ + 1) * η) = Real.exp (IsLogExpLePred8 h η μ * η) * Real.exp η := by
      rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have h_lt_hyp_1032 : 0 ≤ Real.exp η - 1 := by linarith [Real.add_one_le_exp η]
    calc h * (Real.exp (IsLogExpLePred8 h η μ * η) * Real.exp η) - h * Real.exp (IsLogExpLePred8 h η μ * η)
        = h * Real.exp (IsLogExpLePred8 h η μ * η) * (Real.exp η - 1) := by ring
      _ ≤ h * (1 + 2 * β₀) * (2 * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h_le_hyp_2834.trans h_exp_le_hyp_84) hh.le) he1 h_lt_hyp_1032 (by nlinarith)
  have hρ : |ConvexMeasureNs188.rho r i| ≤ (r : ℝ) / 2 := by
    unfold ConvexMeasureNs188.rho
    have hi : (i : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 i.isLt
    have matrix_linear_eq_zero_lem_1390 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have ha : |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i)|
      ≤ 2 / (3 * h) * |μ' - μ| * ((r : ℝ) / 2) := by
    have heq : ((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i)
        = -(2 / (3 * h)) * (μ' - μ) * ConvexMeasureNs188.rho r i := by
      field_simp
      ring
    rw [heq, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 / (3 * h))]
    exact mul_le_mul_of_nonneg_left hρ (by positivity)
  have hs : |(artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) - artinGaloisDef_1022 (n := k) f h η r h β i j μ| ≤ 34 * k * η := by
    rw [hdiff, abs_mul, abs_of_nonneg polynomial_rings_eq_lem_496]
    have hmax : |((((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal : ℝ) -
        (((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i).toNNReal : ℝ))| ≤
        |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i)| := by
      rw [Real.coe_toNNReal', Real.coe_toNNReal']
      exact abs_max_sub_max_le_abs _ _ _
    have zmodDef_48 : 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((50 * (k : ℝ)) / 2) =
        100 / 3 * (1 + 2 * β₀) * (k * η) := by
      field_simp
      ring
    have h_eq_hyp_3694 : 0 ≤ (k : ℝ) * η := by positivity
    calc _ ≤ |((r : ℝ) / 2 + (1 - 2 * μ' / (3 * h)) * ConvexMeasureNs188.rho r i) - ((r : ℝ) / 2 + (1 - 2 * μ / (3 * h)) * ConvexMeasureNs188.rho r i)| * 1 :=
          mul_le_mul hmax hb1 polynomial_rings_eq_lem_496 (abs_nonneg _)
      _ ≤ 2 / (3 * h) * (h * (1 + 2 * β₀) * (2 * η)) * ((r : ℝ) / 2) := by
          rw [mul_one]
          refine ha.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h_step_hyp_1354.trans h_eq_hyp_7156) (by positivity)) (by positivity))
      _ = 100 / 3 * (1 + 2 * β₀) * (k * η) := by rw [hr]; push_cast; exact zmodDef_48
      _ ≤ 34 * k * η := by nlinarith
  have h_val_hyp_260 : (D : ℝ) * η ≤ 1 := by
    rcases Nat.eq_zero_or_pos D with h0 | h0
    · simp [h0]
    · have hD0 : (0 : ℝ) < D := by exact_mod_cast h0
      have := (le_div_iff₀ hD0).1 h_eq_hyp_2760
      linarith
  have core_arithmetic_eq_of_has_deriv_lem_2 : (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - D * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) =
      (D / (64 * k)) * ((artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) - artinGaloisDef_1022 (n := k) f h η r h β i j μ) := by ring
  rw [core_arithmetic_eq_of_has_deriv_lem_2, abs_mul, abs_of_nonneg (by positivity)]
  calc (D : ℝ) / (64 * k) * |(artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) - artinGaloisDef_1022 (n := k) f h η r h β i j μ| ≤ (D : ℝ) / (64 * k) * (34 * k * η) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 34 / 64 * (D * η) := by field_simp
    _ ≤ 3 / 5 := by nlinarith

theorem convex_measure_prop_lem_154 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) {j : ℕ} {μ : ℝ} (coeff_ne_zero_of_val_lem : artinGaloisDef_1022 (n := k) f h η r h β i j μ ≠ 0) :
    j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) := by
  obtain ⟨hμ, hjk, hK0, h_step_hyp_7152⟩ := matrix_det_sum_ne_zero_lem_4 f h_le_hyp_860 β i coeff_ne_zero_of_val_lem
  have hmem := exp_le_lem_186 hh hη hμ
  have h_le_hyp_4364 : (0 : ℝ) ≤ (IsLogExpLePred8 h η μ : ℝ) := by exact_mod_cast hK0
  refine ⟨hjk, ?_, ?_⟩
  · have : h ≤ h * Real.exp (IsLogExpLePred8 h η μ * η) :=
      le_mul_of_one_le_right hh.le (Real.one_le_exp (by positivity))
    linarith [hmem.1]
  · exact hmem.2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h_step_hyp_7152) hh.le)

theorem convex_measure_prop_lem_260 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (h_eq_hyp_2760 : η ≤ 1 / D) (n : ℕ) {j : ℕ} (hj : j < n) (μ : ℝ) (α : ℕ) :
    (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ = 1 ∧ (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ = 1) ∨
      (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ = 0 ∧ ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ = 0 ∨ ((α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2))) := by
  classical
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_step_hyp_38906 => convex_measure_le_lem_2772 core_arithmetic_exists_lem_758 α (convex_measure_prop_lem_1470 f β i h_step_hyp_38906 μ')
  have hle : ∀ j' μ', slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  by_cases hμ : 0 < μ
  · rw [exp_iff_lem_2 hμ]
    simp only [AbelianHeightsNs136.IsCoreArithmeticLtPred22]
    by_cases hlt : j < IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n (IsLogExpLePred8 h η μ)
    · left
      refine ⟨if_pos hlt, ?_⟩
      exact (exp_iff_lem_12 _ hanti hle hj _).1 hlt μ (exp_le_lem_186 hh hη hμ).1 (exp_le_lem_186 hh hη hμ).2
    · right
      refine ⟨if_neg hlt, ?_⟩
      by_cases hz : (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ = 0
      · exact Or.inl hz
      · right
        have hpos : (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) := by
          by_contra hc
          apply hz
          unfold slice
          rw [Real.toNNReal_eq_zero.2 (by linarith)]
          simp
        have hsne : artinGaloisDef_1022 (n := k) f h η r h β i j μ ≠ 0 := by
          intro h0
          rw [h0] at hpos
          simp at hpos
          linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
        obtain ⟨-, -, hK0, h_step_hyp_7152⟩ := matrix_det_sum_ne_zero_lem_4 f h_le_hyp_860 β i hsne
        have hnot : ¬ ∀ μ', h * Real.exp (IsLogExpLePred8 h η μ * η) < μ' → μ' ≤ h * Real.exp ((IsLogExpLePred8 h η μ + 1) * η) →
            (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ' = 1 := fun core_arithmetic_eq_lem_7230 => hlt ((exp_iff_lem_12 _ hanti hle hj _).2 core_arithmetic_eq_lem_7230)
        push_neg at hnot
        obtain ⟨μ', h1, h2, hne1⟩ := hnot
        have hμ' : 0 < μ' := lt_of_le_of_lt (by positivity) h1
        have hK' : IsLogExpLePred8 h η μ' = IsLogExpLePred8 h η μ := convex_measure_eq_of_exp_lem_12 hh hη h1 h2
        have hx' : (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) < α + 1 := by
          by_contra hc
          apply hne1
          unfold slice
          have h_eq_hyp_8490 : (1 : ℝ≥0) ≤ Real.toNNReal ((D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ' : ℝ) / (64 * k) - α) := by
            rw [← Real.toNNReal_one]
            exact Real.toNNReal_le_toNNReal (by linarith)
          exact min_eq_left h_eq_hyp_8490
        have core_arithmetic_eq_lem_15176 := abs_prop_lem_58 f hβ₀ hh hη hr hk β i h_eq_hyp_2760 j hμ hμ' hK' hK0 h_step_hyp_7152
        rw [abs_le] at core_arithmetic_eq_lem_15176
        exact ⟨hpos, by linarith [core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2]⟩
  · right
    refine ⟨by simp [AbelianHeightsNs136.convex_measure_eq_lem_2594, hμ], Or.inl ?_⟩
    have hs0 : artinGaloisDef_1022 (n := k) f h η r h β i j μ = 0 := by
      by_contra h0
      exact hμ (matrix_det_sum_ne_zero_lem_4 f h_le_hyp_860 β i h0).1
    simp [slice, hs0]

theorem convex_measure_prop_lem_1518 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D) (n : ℕ) (matrix_linear_eq_lem_14132 : k ≤ n) (α : ℕ) :
    IsArtinGaloisNeZeroPred36 β₀ η k (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n) := by
  classical
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < 64 * k := by linarith
  have hanti : ∀ j' j'' μ', j' ≤ j'' → slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j'' μ' ≤ slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j' μ' :=
    fun j' j'' μ' h_step_hyp_38906 => convex_measure_le_lem_2772 core_arithmetic_exists_lem_758 α (convex_measure_prop_lem_1470 f β i h_step_hyp_38906 μ')
  have hle : ∀ j' μ', slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α j' μ' ≤ 1 := fun j' μ' => min_le_left _ _
  have matrix_linear_le_lem_796 : ∀ (K : ℤ) (j : ℕ), (∀ μ, h * Real.exp (K * η) < μ → μ ≤ h * Real.exp ((K + 1) * η) →
      (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ = 1) → j < k ∧ 0 ≤ K ∧ (K + 1) * η ≤ β₀ := by
    intro K j hP
    have hlt : h * Real.exp (K * η) < h * Real.exp ((K + 1) * η) :=
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hh
    have h1 := hP _ hlt le_rfl
    have coeff_ne_zero_of_val_lem : artinGaloisDef_1022 (n := k) f h η r h β i j (h * Real.exp ((K + 1) * η)) ≠ 0 := by
      intro h0
      rw [slice, h0] at h1
      simp at h1
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    obtain ⟨-, hjk, hK0, h_step_hyp_7152⟩ := matrix_det_sum_ne_zero_lem_4 f h_le_hyp_860 β i coeff_ne_zero_of_val_lem
    rw [convex_measure_eq_of_exp_lem_12 hh hη hlt le_rfl] at hK0 h_step_hyp_7152
    exact ⟨hjk, hK0, h_step_hyp_7152⟩
  constructor
  · intro K
    unfold IsExpCardLePred
    refine (Finset.card_le_card (t := Finset.range k) fun j hj => ?_).trans (Finset.card_range k).le
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact (matrix_linear_le_lem_796 K j hj.2).1
  · intro K hK
    have h_eq_zero_hyp_120 : 0 < n := by omega
    have hpos : 0 < IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n K := Nat.pos_of_ne_zero hK
    have hP := (exp_iff_lem_12 _ hanti hle h_eq_zero_hyp_120 K).1 hpos
    exact ⟨(matrix_linear_le_lem_796 K 0 hP).2.1, (matrix_linear_le_lem_796 K 0 hP).2.2⟩

theorem sum_lt_lem_44 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hh : 0 < h) (hη : 0 < η) {r : ℕ}
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (j : ℕ) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  by_cases hc : j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀)
  · rw [if_pos hc, Finset.sum_boole, mul_one]
    exact_mod_cast card_le_lem_872 _ D
  · rw [if_neg hc, mul_zero]
    refine (Finset.sum_eq_zero fun α _ => if_neg fun hα => hc ?_).le
    have coeff_ne_zero_of_val_lem : artinGaloisDef_1022 (n := k) f h η r h β i j μ ≠ 0 := by
      intro h0
      have := hα.1
      rw [h0] at this
      simp at this
      linarith [(Nat.cast_nonneg α : (0 : ℝ) ≤ α)]
    exact convex_measure_prop_lem_154 f h_le_hyp_860 hh hη β i coeff_ne_zero_of_val_lem

theorem sum_mem_lem_1198 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D) (n : ℕ) (matrix_linear_eq_lem_14132 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, (((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) -
        (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ)) ^ 2 ≤
      2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  refine le_trans (Finset.sum_le_sum fun α _ => ?_) (sum_lt_lem_44 f h_le_hyp_860 hh hη β i D j μ)
  have hS0 : (0 : ℝ) ≤ ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) := NNReal.coe_nonneg _
  have hS1 : ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ ≤ 1)
  rcases convex_measure_prop_lem_260 f h_le_hyp_860 hβ₀ hh hη hr hk β i h_eq_hyp_2760 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, h2]
    split_ifs <;> norm_num
  · rw [h1, if_pos h2]
    push_cast
    nlinarith

theorem log_card_sum_le_lem_2 (h_le_hyp_860 : ∀ t, IsArtinGaloisNeZeroPred36 β₀ η k (f t)) (hβ₀ : β₀ ≤ 1 / 100) (hh : 0 < h)
    (hη : 0 < η) {r : ℕ} (hr : r = 50 * k) (hk : 1 ≤ k) (β : Fin N × Fin k × Fin M) (i : Fin (r + 1))
    {D : ℕ} (hD : 0 < D) (h_eq_hyp_2760 : η ≤ 1 / D) (n : ℕ) (matrix_linear_eq_lem_14132 : k ≤ n) {j : ℕ} (hj : j < n) (μ : ℝ) :
    ∑ α ∈ Finset.range D, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) ≤
      ∑ α ∈ Finset.range D, (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) +
        2 * (if j < k ∧ μ ∈ Set.Ioc h (h * Real.exp β₀) then 1 else 0) := by
  classical
  have h_abs_hyp_36 : ∀ α, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) ≤ (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by
    intro α
    have hS1 : ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ) ≤ 1 := by exact_mod_cast (min_le_left _ _ : (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ ≤ 1)
    have hI0 : (0 : ℝ) ≤ (if (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    rcases convex_measure_prop_lem_260 f h_le_hyp_860 hβ₀ hh hη hr hk β i h_eq_hyp_2760 n hj μ α with ⟨h1, h2⟩ | ⟨h1, h2 | h2⟩
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, h2]; push_cast; linarith
    · rw [h1, if_pos h2]; push_cast; linarith
  calc ∑ α ∈ Finset.range D, ((slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) j μ : ℝ)
      ≤ ∑ α ∈ Finset.range D, ((AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + (if (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0)) := Finset.sum_le_sum fun α _ => h_abs_hyp_36 α
    _ = ∑ α ∈ Finset.range D, (AbelianHeightsNs136.convex_measure_eq_lem_2594 (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (IsExpCardLePred (slice D (64 * k) (artinGaloisDef_1022 (n := k) f h η r h β i) α) h η n)) h η j μ : ℝ) + ∑ α ∈ Finset.range D, (if (α : ℝ) < (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) ∧ (D : ℝ) * (artinGaloisDef_1022 (n := k) f h η r h β i j μ : ℝ) / (64 * k) < α + 2 then (1 : ℝ) else 0) := Finset.sum_add_distrib
    _ ≤ _ := add_le_add le_rfl (sum_lt_lem_44 f h_le_hyp_860 hh hη β i D j μ)

end CoreArithmeticNs1118

end ArtinDedekindLSeries.ArtinGaloisNs38.ConvexMeasureNs1836
