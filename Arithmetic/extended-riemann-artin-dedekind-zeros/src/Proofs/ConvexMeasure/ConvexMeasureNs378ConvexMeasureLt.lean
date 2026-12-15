module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1570MatrixLinearExists
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs378

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem convex_measure_lt_lem_194 {g : CoreArithmeticNs2422} {i i' : ℕ} {μ : ℝ} (h : μ ∈ g.absDef_114 i) (h' : μ ∈ g.absDef_114 i') : i = i' := by
  simp only [CoreArithmeticNs2422.absDef_114, Set.mem_Ioc] at h h'
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  by_contra coeff_ne_zero_of_val_lem
  rcases Nat.lt_or_gt_of_ne coeff_ne_zero_of_val_lem with hlt | hlt
  · have hle : ((i : ℝ) + 1) * g.η ≤ (i' : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h.2, h'.1]
  · have hle : ((i' : ℝ) + 1) * g.η ≤ (i : ℝ) * g.η := by
      have : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
    have := Real.exp_le_exp.2 hle
    nlinarith [h'.2, h.1]

private theorem convex_measure_le_lem_364 {g : CoreArithmeticNs2422} {κ m : ℕ} {i₀ kl val_fld_1420 : ℕ} (α : MatrixLinearNs1586 κ m) (j : ℕ) {i : ℕ} {μ : ℝ}
    (hμ : μ ∈ g.absDef_114 i) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α j μ = if i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420) ∧
      ((i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)) then 1 else 0 := by
  unfold IsSumZmodLePred
  by_cases hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)
  · rw [Finset.sum_eq_single_of_mem i hi]
    · by_cases hc : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m)
      · rw [if_pos hc, if_pos ⟨hi, hc⟩, Set.indicator_of_mem hμ]; rfl
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    · intro b _ hb
      split_ifs
      · exact Set.indicator_of_notMem (fun h => hb (convex_measure_lt_lem_194 h hμ)) _
      · rfl
  · rw [if_neg (fun h => hi h.1)]
    refine Finset.sum_eq_zero (fun b hb => ?_)
    split_ifs
    · exact Set.indicator_of_notMem (fun h => hi (convex_measure_lt_lem_194 h hμ ▸ hb)) _
    · rfl

private theorem convex_measure_le_lem_3580 {g : CoreArithmeticNs2422} {κ m : ℕ} {i₀ kl val_fld_1420 : ℕ} (α : MatrixLinearNs1586 κ m) (j : ℕ) (μ : ℝ) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α j μ ≤ 1 := by
  by_cases h : ∃ i, μ ∈ g.absDef_114 i
  · obtain ⟨i, hi⟩ := h
    rw [convex_measure_le_lem_364 α j hi]
    split_ifs <;> simp
  · push_neg at h
    unfold IsSumZmodLePred
    rw [Finset.sum_eq_zero (fun b _ => by split_ifs <;> simp [Set.indicator_of_notMem (h b)])]
    exact zero_le_one

private theorem convex_measure_prop_lem_516 {g : CoreArithmeticNs2422} {κ m : ℕ} {i₀ kl val_fld_1420 : ℕ} (α : MatrixLinearNs1586 κ m) :
    ConvexMeasureNs1910 m (IsSumZmodLePred g i₀ kl val_fld_1420 α) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => convex_measure_le_lem_3580 α j μ⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold IsSumZmodLePred
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_const.indicator measurableSet_Ioc
    · exact measurable_const
  · unfold IsSumZmodLePred
    refine Finset.sum_le_sum (fun i _ => ?_)
    by_cases h1 : (i₀ ≤ i ∧ (α.2 : ℕ) + (j + 1) < m) ∨ (i < i₀ ∧ j + 1 < m)
    · have h2 : (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) := by omega
      rw [if_pos h1, if_pos h2]
    · rw [if_neg h1]; positivity
  · funext μ
    unfold IsSumZmodLePred
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg (by omega)]

private theorem convex_measure_prop_lem_1272 {g : CoreArithmeticNs2422} {κ m : ℕ} {i₀ kl val_fld_1420 : ℕ} (hK : i₀ + val_fld_1420 ≤ g.K) (α : MatrixLinearNs1586 κ m) :
    g.CoreArithmeticNs2604 (IsSumZmodLePred g i₀ kl val_fld_1420 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => by rw [convex_measure_le_lem_364 α j hμ, convex_measure_le_lem_364 α j hμ'], fun j μ h => ?_⟩
  unfold IsSumZmodLePred
  refine Finset.sum_eq_zero (fun i hi => ?_)
  have h_step_hyp_53404 : i < g.K := by
    have := (Finset.mem_Ico.1 hi).2
    omega
  split_ifs
  · exact Set.indicator_of_notMem (h i h_step_hyp_53404) _
  · rfl

private theorem convex_measure_exists_lem_532 {g : CoreArithmeticNs2422} {κ m : ℕ} {i₀ kl val_fld_1420 : ℕ} (artin_galois_exists_lem_838 : kl ≤ i₀) (α : MatrixLinearNs1586 κ m) (j : ℕ) (μ : ℝ)
    (h : IsSumZmodLePred g i₀ kl val_fld_1420 α j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ - kl + (kl + val_fld_1420)), μ ∈ g.absDef_114 i := by
  unfold IsSumZmodLePred at h
  obtain ⟨i, hi, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have heq : i₀ - kl + (kl + val_fld_1420) = i₀ + val_fld_1420 := by omega
  refine ⟨i, heq ▸ hi, ?_⟩
  split_ifs at coeff_ne_zero_of_val_lem
  · by_contra hμ
    exact coeff_ne_zero_of_val_lem (Set.indicator_of_notMem hμ _)
  · exact absurd rfl coeff_ne_zero_of_val_lem

private theorem exp_le_lem_26 : Real.exp (1 / 5) ≤ 5 / 4 := by
  have h1 : Real.exp (1 / 5) ^ 5 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp 1 < (5 / 4 : ℝ) ^ 5 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  by_contra hlt
  push_neg at hlt
  have : (5 / 4 : ℝ) ^ 5 ≤ Real.exp (1 / 5) ^ 5 := pow_le_pow_left₀ (by norm_num) hlt.le 5
  linarith

theorem convex_measure_prop_of_prime_lem_42 {C c c₀ : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} (hE : ConvexMeasureNs1330 c sc g) {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl val_fld_1420 : ℕ} (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) (hC : 10 ≤ C) (hc : c₀ + 2 ≤ c) {q₀ : ℕ}
    (hq₀ : q₀.Prime) (h_le_hyp_13914 : 4 / ε ≤ q₀) (h_step_hyp_57422 : (q₀ : ℝ) ≤ 10 / ε) (α : MatrixLinearNs1586 κ m) :
    ArtinDedekindLSeries.ConvexMeasureNs1388.MatrixLinearNs708 c₀ sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N := by
  obtain ⟨hR, h_eq_hyp_6070, -, -⟩ := hE
  have hT : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have hε := hS.ε_pos
  have h_le_hyp_10118 := hS.card_le_lem_534
  have hΘ := hS.core_arithmetic_le_lem_686
  have hcc : c₀ ≤ c := by omega
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ Θ := by linarith
    exact (pow_le_pow_right₀ h1 (by omega : 2 ≤ c)).trans hS.prop_fld_538
  have prop_fld_1586 : 10 * Θ ≤ sc.T := by nlinarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  have h_le_hyp_7478 : (q₀ : ℝ) ≤ sc.T := by
    have : 10 / ε ≤ 10 * Θ := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hS.prop_fld_1544 (by norm_num)
    linarith
  have artin_galois_exists_lem_838 := hS.submodule_le_lem_178
  have h_step_hyp_50300 := hS.prop_fld_540
  refine ⟨ConvexMeasureNs326.mono hcc hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ val_fld_5822) hcc).trans h_eq_hyp_6070, hq₀,
    h_le_hyp_7478, by omega, ?_, hS.prop_fld_800.trans hS.r_le_n, convex_measure_prop_lem_516 α, convex_measure_le_lem_3580 α, convex_measure_prop_lem_1272 h_step_hyp_50300 α,
    convex_measure_exists_lem_532 artin_galois_exists_lem_838 α, ?_, ?_⟩
  ·
    have hη := g.val_fld_6058
    have h_le_hyp_12562 := hS.prop_fld_1322
    have h_log_le_hyp_998 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by rw [one_le_inv₀ hε]; linarith)
    have h_le_hyp_2592 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
      rw [hS.core_arithmetic_ne_lem_212]; exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_998 hη.le)
    have h_step_hyp_35196 : (val_fld_1420 : ℝ) < Real.log 2 / g.η + 1 := by
      rw [hS.log_eq_fld_2]; exact Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
    have hL : ((kl + val_fld_1420 : ℕ) : ℝ) * g.η ≤ Real.log ε⁻¹ + Real.log 2 + 1 / 5 := by
      push_cast
      have e1 : (kl : ℝ) * g.η ≤ Real.log ε⁻¹ + g.η := by
        have := mul_le_mul_of_nonneg_right h_le_hyp_2592.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      have e2 : (val_fld_1420 : ℝ) * g.η ≤ Real.log 2 + g.η := by
        have := mul_le_mul_of_nonneg_right h_step_hyp_35196.le hη.le
        rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      nlinarith
    calc Real.exp (((kl + val_fld_1420 : ℕ) : ℝ) * g.η) ≤ Real.exp (Real.log ε⁻¹ + Real.log 2 + 1 / 5) :=
          Real.exp_le_exp.2 hL
      _ = ε⁻¹ * 2 * Real.exp (1 / 5) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), Real.exp_log (by norm_num)]
      _ ≤ ε⁻¹ * 2 * (5 / 4) := by gcongr; exact exp_le_lem_26
      _ ≤ q₀ * (1 - 1 / sc.T) := by
          have h1 : 1 - 1 / sc.T ≥ 99 / 100 := by
            rw [ge_iff_le, le_sub_comm, div_le_iff₀ (by linarith)]; nlinarith
          have h2 : 4 * ε⁻¹ ≤ q₀ := by rw [← div_eq_mul_inv]; exact h_le_hyp_13914
          have h3 : 0 ≤ ε⁻¹ := by positivity
          nlinarith
  ·
    have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q₀ := by exact_mod_cast hq₀.one_lt.le
    have h_lt_hyp_398 : (q₀ : ℝ) ≤ C / ε := by
      refine h_step_hyp_57422.trans (div_le_div_of_nonneg_right ?_ hε.le)
      exact_mod_cast hC
    have h_le_hyp_2564 : (1 : ℝ) ≤ C / ε := polynomial_rings_eq_lem_774.trans h_lt_hyp_398
    calc (q₀ : ℝ) ^ m * sc.T ^ c₀ ≤ (C / ε) ^ r * sc.T ^ c := by
          gcongr
          · exact (pow_le_pow_left₀ (by linarith) h_lt_hyp_398 m).trans (pow_le_pow_right₀ h_le_hyp_2564 hS.prop_fld_800)
      _ ≤ N := hS.convex_measure_le_lem_1188
  · have := hS.log_le_fld_50
    nlinarith


theorem card_sum_le_lem_14 {ι : Type} [Fintype ι] {T e' τ H : ℝ} (y : ι → ℝ) (hT : (10 : ℝ) ^ 12 ≤ T)
    (he'0 : 0 ≤ e') (matrix_linear_eq_zero_lem_1192 : e' ≤ (T ^ 21)⁻¹) (h_le_hyp_8702 : 0 ≤ τ) (hτ : τ ≤ (T ^ 84)⁻¹) (hy0 : ∀ i, 0 ≤ y i)
    (hy : ∀ i, y i ≤ (T ^ 100)⁻¹) (hM : (Fintype.card ι : ℝ) ≤ T) (hH : H ≤ T ^ 2) :
    2 * (∑ i, (70 * e' + 20 * coreArithmeticDef_620 (2 * y i + 2 * τ) (4 * T)) +
      √(2 * ((Fintype.card ι : ℝ) * (T ^ 100)⁻¹) +
        (2 * ∑ i, (70 * e' + 20 * coreArithmeticDef_620 (2 * y i + 2 * τ) (4 * T))) * √H)) ≤
      T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have val_fld_5822 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have val_fld_2864 : (0 : ℝ) < T := lt_of_lt_of_le one_pos val_fld_5822
  set u := T⁻¹ with h_step_hyp_27284
  have hu0 : 0 < u := inv_pos.2 val_fld_2864
  have h_step_hyp_4510 : u * T = 1 := inv_mul_cancel₀ val_fld_2864.ne'
  have hu1 : u ≤ ((10 : ℝ) ^ 12)⁻¹ := by
    rw [h_step_hyp_27284]
    exact inv_anti₀ (by positivity) hT
  have hu : u ≤ 1 / 1000 := by
    refine hu1.trans ?_
    norm_num
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, (T ^ k)⁻¹ = u ^ k := fun k => by rw [h_step_hyp_27284, inv_pow]
  simp only [deriv_coeff_nat_deg_le_lem_6] at matrix_linear_eq_zero_lem_1192 hτ hy
  have hgoal : u ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have h1 : T ^ (-1 : ℝ) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    rw [Real.rpow_neg_one] at h1
    exact h1
  refine le_trans ?_ hgoal
  have h_step_hyp_30140 : ∀ i, coreArithmeticDef_620 (2 * y i + 2 * τ) (4 * T) ≤ 3 * u ^ 21 := by
    intro i
    have hx0 : 0 ≤ 2 * y i + 2 * τ := by linarith [hy0 i]
    have h_le_hyp_8278 : u ^ 100 ≤ u ^ 84 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
    have hx : 2 * y i + 2 * τ ≤ 4 * u ^ 84 := by linarith [hy i]
    have h_le_hyp_11606 : 4 * u ^ 84 ≤ 1 / 2 := by
      have : u ^ 84 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
      linarith
    have hb := AnalyticZeroFree.abs_le_lem_310 hx0 (hx.trans h_le_hyp_11606)
    have hsq : √(2 * y i + 2 * τ) ≤ 2 * u ^ 42 := by
      rw [Real.sqrt_le_left (by positivity)]
      · nlinarith [hx]
    have h_step_hyp_16180 : (2 * y i + 2 * τ) * (4 * T) ≤ u ^ 42 := by
      have h1 : (2 * y i + 2 * τ) * (4 * T) ≤ 4 * u ^ 84 * (4 * T) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
      have h2 : 4 * u ^ 84 * (4 * T) = 16 * u ^ 83 := by
        have : u ^ 84 = u ^ 83 * u := pow_succ u 83
        rw [this]
        calc 4 * (u ^ 83 * u) * (4 * T) = 16 * u ^ 83 * (u * T) := by ring
          _ = 16 * u ^ 83 := by rw [h_step_hyp_4510, mul_one]
      have h3 : 16 * u ^ 83 ≤ u ^ 42 := by
        have h5 : u ^ 83 = u ^ 42 * u ^ 41 := by rw [← pow_add]
        have core_arithmetic_eq_lem_23628 : u ^ 41 ≤ u := pow_le_of_le_one hu0.le (by linarith) (by norm_num)
        have h7 : 0 ≤ u ^ 42 := by positivity
        rw [h5]
        nlinarith
      linarith
    unfold coreArithmeticDef_620
    rw [Real.sqrt_le_left (by positivity)]
    · have : (3 * u ^ 21) ^ 2 = 9 * u ^ 42 := by ring
      rw [this]
      have h_dvd_hyp_98 : 0 ≤ u ^ 42 := by positivity
      linarith
  have h_lt_hyp_1928 : u ≤ 1 := by linarith
  have h_le_hyp_176 : ∀ i, 0 ≤ coreArithmeticDef_620 (2 * y i + 2 * τ) (4 * T) := fun i => by unfold coreArithmeticDef_620; positivity
  set E := ∑ i, (70 * e' + 20 * coreArithmeticDef_620 (2 * y i + 2 * τ) (4 * T)) with h_step_hyp_57566
  have h_step_hyp_4904 : 0 ≤ E := Finset.sum_nonneg (fun i _ => by have := h_le_hyp_176 i; positivity)
  have h_det_hyp_42 : (Fintype.card ι : ℝ) * u ≤ 1 := by
    calc (Fintype.card ι : ℝ) * u ≤ T * u := mul_le_mul_of_nonneg_right hM hu0.le
      _ = 1 := by rw [mul_comm]; exact h_step_hyp_4510
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have hE : E ≤ 130 * u ^ 20 := by
    have h1 : E ≤ ∑ _i : ι, 130 * u ^ 21 := Finset.sum_le_sum (fun i _ => by
      have := h_step_hyp_30140 i
      linarith)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h2 : (Fintype.card ι : ℝ) * (130 * u ^ 21) = 130 * u ^ 20 * ((Fintype.card ι : ℝ) * u) := by ring
    have h3 : 0 ≤ 130 * u ^ 20 := by positivity
    nlinarith
  have h_exp_le_hyp_142 : √H ≤ T := by
    rw [Real.sqrt_le_left val_fld_2864.le]
    exact hH
  rw [deriv_coeff_nat_deg_le_lem_6 100]
  have core_arithmetic_prop_lem_2620 : 2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H ≤ u ^ 18 := by
    have h1 : E * √H ≤ 130 * u ^ 20 * T := mul_le_mul hE h_exp_le_hyp_142 (Real.sqrt_nonneg _) (by positivity)
    have h2 : 130 * u ^ 20 * T = 130 * u ^ 19 := by
      calc 130 * u ^ 20 * T = 130 * u ^ 19 * (u * T) := by ring
        _ = 130 * u ^ 19 := by rw [h_step_hyp_4510, mul_one]
    have h3 : (Fintype.card ι : ℝ) * u ^ 100 ≤ u ^ 99 := by
      have : (Fintype.card ι : ℝ) * u ^ 100 = u ^ 99 * ((Fintype.card ι : ℝ) * u) := by ring
      rw [this]
      have : 0 ≤ u ^ 99 := by positivity
      nlinarith
    have h4 : u ^ 99 ≤ u ^ 19 := pow_le_pow_of_le_one hu0.le h_lt_hyp_1928 (by norm_num)
    have h5 : u ^ 19 = u ^ 18 * u := pow_succ u 18
    have core_arithmetic_eq_lem_23628 : 0 ≤ u ^ 18 := by positivity
    have h7 : u ^ 18 * u ≤ u ^ 18 * (1 / 1000) := mul_le_mul_of_nonneg_left hu core_arithmetic_eq_lem_23628
    nlinarith
  have hs : √(2 * ((Fintype.card ι : ℝ) * u ^ 100) + 2 * E * √H) ≤ u ^ 9 := by
    rw [Real.sqrt_le_left (by positivity)]
    calc _ ≤ u ^ 18 := core_arithmetic_prop_lem_2620
      _ = (u ^ 9) ^ 2 := by ring
  have h_eq_hyp_32 : u ^ 9 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_lt_hyp_1928 (by norm_num)
  have h_le_hyp_11598 : u ^ 20 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le h_lt_hyp_1928 (by norm_num)
  have h2 : u ^ 2 ≤ u * (1 / 1000) := by
    have : u ^ 2 = u * u := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hu hu0.le
  nlinarith

end ArtinDedekindLSeries.ConvexMeasureNs378
