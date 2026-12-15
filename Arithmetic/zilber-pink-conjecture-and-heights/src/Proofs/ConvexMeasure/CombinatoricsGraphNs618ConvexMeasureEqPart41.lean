module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogLe372

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ConvexMeasureNs1288

theorem convex_measure_eq_zero_lem_610 (g : CoreArithmeticNs2422) (iA : ℕ) (Q : ℝ) {m : ℕ} (hm : m ≠ 0) (μ : ℝ) :
    IsLogExpNeZeroPred g iA Q m μ = 0 := by
  simp [IsLogExpNeZeroPred, CoreArithmeticNs2422.sumDef_520, hm]

theorem convex_measure_le_lem_1724 (g : CoreArithmeticNs2422) (iA n : ℕ) {Q : ℝ} (hQ : 1 ≤ Q) :
    IsPrimeSumIntegralNeZeroPred n (IsLogExpNeZeroPred g iA Q) ≤ Q := by
  obtain ⟨-, -, hle, hsupp⟩ := log_exp_ne_zero_lem_4 g iA hQ
  set lo := expDef_36 g (iA + 1) with hlo
  set hi := expDef_36 g iA * Q * Real.exp (-g.η) with hhi
  have hb := g.val_fld_5168
  have h_le_hyp_15048 : 0 < lo := mul_pos hb (Real.exp_pos _)
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := by linarith
  have h_le_hyp_13028 : hi ≤ lo * Q := by
    have h1 : Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η) ≤ Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      nlinarith [g.val_fld_6058]
    have h_eq_hyp_9456 : 0 ≤ g.β * Q := mul_nonneg hb.le h_ne_zero_hyp_604
    simp only [hhi, hlo, expDef_36]
    calc g.β * Real.exp ((iA : ℝ) * g.η) * Q * Real.exp (-g.η)
        = g.β * Q * (Real.exp ((iA : ℝ) * g.η) * Real.exp (-g.η)) := by ring
      _ ≤ g.β * Q * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) := mul_le_mul_of_nonneg_left h1 h_eq_hyp_9456
      _ = g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η) * Q := by ring
  set G : ℝ → ℝ := (Set.Ioc lo hi).indicator (fun _ => lo⁻¹) with h_step_hyp_17858
  have h_ne_zero_hyp_1506 : ∀ μ, 0 ≤ G μ := fun μ => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr h_le_hyp_15048.le) μ
  have hnn : ∀ μ, 0 ≤ (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) / μ := by
    intro μ
    by_cases h0 : IsLogExpNeZeroPred g iA Q 0 μ = 0
    · simp [h0]
    · have hμ : 0 < μ := h_le_hyp_15048.trans (hsupp 0 μ h0).1
      exact div_nonneg (NNReal.coe_nonneg _) hμ.le
  have matrix_linear_exists_lem_288 : ∀ μ, (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) / μ ≤ G μ := by
    intro μ
    by_cases h0 : IsLogExpNeZeroPred g iA Q 0 μ = 0
    · simpa [h0] using h_ne_zero_hyp_1506 μ
    · obtain ⟨h1, h2⟩ := hsupp 0 μ h0
      have hμ : 0 < μ := h_le_hyp_15048.trans h1
      have hmem : μ ∈ Set.Ioc lo hi := ⟨h1, h2⟩
      rw [h_step_hyp_17858, Set.indicator_of_mem hmem]
      have ha : (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) ≤ 1 := by exact_mod_cast hle 0 μ
      calc (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) / μ ≤ 1 / μ := div_le_div_of_nonneg_right ha hμ.le
        _ ≤ 1 / lo := one_div_le_one_div_of_le h_le_hyp_15048 h1.le
        _ = lo⁻¹ := one_div lo
  have h_mem_hyp_1506 : Integrable G := by
    rw [h_step_hyp_17858]
    exact (integrableOn_const (by simp [Real.volume_Ioc])).integrable_indicator measurableSet_Ioc
  have h_step_hyp_63052 : ∫ μ, G μ = volume.real (Set.Ioc lo hi) * lo⁻¹ := by
    rw [h_step_hyp_17858, integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  have hvol : volume.real (Set.Ioc lo hi) ≤ lo * Q := by
    rw [Real.volume_real_Ioc]
    exact max_le (by linarith) (mul_nonneg h_le_hyp_15048.le h_ne_zero_hyp_604)
  have h_integral_hyp_38 : ∫ μ in Set.Ioi (0 : ℝ), (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) / μ ≤ Q := by
    calc ∫ μ in Set.Ioi (0 : ℝ), (IsLogExpNeZeroPred g iA Q 0 μ : ℝ) / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), G μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall hnn) h_mem_hyp_1506.integrableOn
            (Filter.Eventually.of_forall matrix_linear_exists_lem_288)
      _ ≤ ∫ μ, G μ := setIntegral_le_integral h_mem_hyp_1506 (Filter.Eventually.of_forall h_ne_zero_hyp_1506)
      _ = volume.real (Set.Ioc lo hi) * lo⁻¹ := h_step_hyp_63052
      _ ≤ lo * Q * lo⁻¹ := mul_le_mul_of_nonneg_right hvol (inv_nonneg.mpr h_le_hyp_15048.le)
      _ = Q := by field_simp
  unfold IsPrimeSumIntegralNeZeroPred
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using h_ne_zero_hyp_604
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hn)]
    · exact h_integral_hyp_38
    · intro m _ hm
      simp [convex_measure_eq_zero_lem_610 g iA Q hm]

end ConvexMeasureNs1288

namespace ArtinGaloisNs2930

theorem convex_measure_le_lem_3860 {w : CombinatoricsGraphNs232 L} {c cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c cF sc g val_fld_3224 σ p κ) (α : κ) :
    IsPrimeSumIntegralNeZeroPred sc.n (IsLogExpNeZeroPred g (K.iA α) (artinGaloisDef_1616 p)) ≤ val_fld_3224 := by
  obtain ⟨-, h_step_hyp_9322, h_step_hyp_55370, -⟩ := ArtinGaloisNs2998.log_le_lem_372 K
  exact (ConvexMeasureNs1288.convex_measure_le_lem_1724 g (K.iA α) sc.n h_step_hyp_9322).trans h_step_hyp_55370

end ArtinGaloisNs2930

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
