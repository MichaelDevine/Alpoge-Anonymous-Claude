module
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872CoreArithmetic1774
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.ConvexMeasure.ConvexMeasureNs1724LogExpIff
public import Proofs.ConvexMeasure.ConvexMeasureNs1596MatrixLinear604
public import Proofs.ConvexMeasure.ConvexMeasureNs1596ConvexMeasureExists
public import Proofs.ConvexMeasure.ConvexMeasureNs1596MatrixLinearMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200

theorem log_le_lem_214 : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {M : ℕ} {z : ℝ} (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50), 1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M →
    100 ≤ z → z ≤ h_step_hyp_47426 → sc.n * Real.log sc.Y ≤ z → ArtinDedekindLSeries.CoreArithmeticNs2922 c' sc (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η)) Θ z :=
  ConvexMeasureNs1596.matrixLinearDef_604

theorem convex_measure_prop_of_log_card_lem_80 : ∀ c' : ℕ, ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ} {sc : CoreArithmeticNs3364} {h η : ℝ}
    {M : ℕ} {z : ℝ} {σ : Type} [Fintype σ] {P : σ → AbelianHeightsNs136} {m N : ℕ} {e : σ → ℕ}
    (hh : 0 < h) (hη : 0 < η) (val_fld_128 : η ≤ 1 / 50), 1 ≤ x → MatrixLinearNs1402 ce c c' B x h_step_hyp_47426 Θ sc h η M → m ≤ sc.n →
    (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → (Fintype.card σ : ℝ) ≤ Θ →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    Θ ^ 20 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 10 : ℝ) →
    ∃ Ω : σ → ℕ, ArtinDedekindLSeries.Frame c' sc (ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1724.IsLogExpIffPred hh hη val_fld_128 0 (TensorLiouvilleNs168.logDef_38 η)) Θ z N (convexMeasureDef_770 h η P) (fun α => 2 ^ e α) Ω :=
  ConvexMeasureNs1596.matrixDef_10

theorem log_le_lem_594 (hH : IsExpGaloisExistsPred) : ∀ c' : ℕ, ∃ h_step_hyp_17068 C₀ : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ c : ℕ, ∀ {B x h_step_hyp_47426 Θ : ℝ}
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {M : ℕ} {z : ℝ} {σ : Type} {P : σ → AbelianHeightsNs136} {m : ℕ} {e : σ → ℕ},
    1 ≤ x → MatrixLinearNs1402 ce c C₀ B x h_step_hyp_47426 Θ sc h η M → m ≤ sc.n → (∀ α, (P α).ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) → z ≤ h_step_hyp_47426 →
    (∀ α, 3 * sc.n * Real.log sc.Y ≤ e α * Real.log 2 ∧ e α * Real.log 2 ≤ z) →
    (∀ α, ((2 ^ e α : ℕ) : ℝ) * (h * sc.T) ^ c' ≤ ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ)) ∧
      (∀ α, Real.log ((2 ^ (e α + 2 * sc.n) : ℕ) : ℝ) + z ≤ sc.T / 2) ∧
      ∀ α (Q : ℕ) [NeZero Q], 2 ^ (e α + 2 * sc.n) ≤ Q → Q ≤ 2 ^ (e α + 2 * sc.n) * 2 ^ e α →
        Nonempty (w.ConvexMeasureNs1206 sc Q (convexMeasureDef_770 h η P α)) :=
  ConvexMeasureNs1596.matrix_linear_mem_of_mvpoly_poly_lem_134 hH

theorem convex_measure_eq_lem_1684 {h η : ℝ} {P : AbelianHeightsNs136} {m n : ℕ} (hh : 0 < h) (hη : 0 < η) (hm : m ≤ n)
    (hP : P.ConvexMeasureSitesNs2 m 0 (TensorLiouvilleNs168.logDef_38 η)) : ArtinDedekindLSeries.sumIntegralDef_12 n (P.convex_measure_eq_lem_2594 h η) = h * P.wt η m 0 (TensorLiouvilleNs168.logDef_38 η) := by
  classical
  obtain ⟨-, -, witt_subspace_eq_zero_lem_174, hsupp⟩ := hP
  have h_eq_hyp_7156 : ∀ μ : ℝ, 0 < μ → ∀ k : ℤ,
      μ ∈ Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ↔ ⌈Real.log (μ / h) / η⌉ - 1 = k := by
    intro μ hμ k
    have h_step_hyp_31348 : 0 < μ / h := div_pos hμ hh
    rw [Set.mem_Ioc, sub_eq_iff_eq_add, Int.ceil_eq_iff]
    have e1 : h * Real.exp (k * η) < μ ↔ (k : ℝ) < Real.log (μ / h) / η := by
      rw [lt_div_iff₀ hη, Real.lt_log_iff_exp_lt h_step_hyp_31348, lt_div_iff₀ hh, mul_comm h]
    have e2 : μ ≤ h * Real.exp ((k + 1) * η) ↔ Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
      rw [div_le_iff₀ hη, Real.log_le_iff_le_exp h_step_hyp_31348, div_le_iff₀ hh, mul_comm h]
    rw [e1, e2]
    push_cast
    constructor
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
    · rintro ⟨a, b⟩; exact ⟨by linarith, b⟩
  have matrix_linear_exists_lem_288 : ∀ j, Set.EqOn (fun μ => ((P.convex_measure_eq_lem_2594 h η j μ : ℝ≥0) : ℝ))
      (fun μ => ∑ k ∈ Finset.Ico 0 (TensorLiouvilleNs168.logDef_38 η),
        (Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η))).indicator (fun _ => (P j k : ℝ)) μ)
      (Set.Ioi 0) := by
    intro j μ hμ
    have hμ' : (0 : ℝ) < μ := hμ
    simp only [Set.indicator_apply, h_eq_hyp_7156 μ hμ']
    rw [Finset.sum_ite_eq]
    simp only [AbelianHeightsNs136.convex_measure_eq_lem_2594, if_pos hμ']
    split_ifs with hk
    · rfl
    · have h0 : P j (⌈Real.log (μ / h) / η⌉ - 1) = 0 := by
        by_contra coeff_ne_zero_of_val_lem
        exact hk (Finset.mem_Ico.mpr (hsupp j _ coeff_ne_zero_of_val_lem))
      simp [h0]
  have h_step_hyp_27402 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), ((P.convex_measure_eq_lem_2594 h η j μ : ℝ≥0) : ℝ) =
      h * ∑ k ∈ Finset.Ico 0 (TensorLiouvilleNs168.logDef_38 η), (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioi (matrix_linear_exists_lem_288 j), integral_finsetSum]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsub : Set.Ioc (h * Real.exp (k * η)) (h * Real.exp ((k + 1) * η)) ⊆ Set.Ioi 0 :=
        fun x hx => lt_trans (mul_pos hh (Real.exp_pos _)) hx.1
      have hle : h * Real.exp (k * η) ≤ h * Real.exp ((k + 1) * η) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hh.le
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub, setIntegral_const,
        Real.volume_real_Ioc, max_eq_left (by linarith), smul_eq_mul]
      ring
    · intro k _
      exact ((integrableOn_const (μ := MeasureTheory.volume) measure_Ioc_lt_top.ne).integrable_indicator
        measurableSet_Ioc).integrableOn
  unfold ArtinDedekindLSeries.sumIntegralDef_12 AbelianHeightsNs136.wt
  simp_rw [h_step_hyp_27402]
  rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ hm]
  rw [Finset.sum_eq_zero (s := Finset.Ico m n) (fun j hj => ?_), add_zero]
  have h_le_hyp_3750 : m ≤ j := (Finset.mem_Ico.mp hj).1
  have hz : ∀ k, P j k = 0 := fun k => witt_subspace_eq_zero_lem_174 j k h_le_hyp_3750
  simp [hz]

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872
