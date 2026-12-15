module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1028LogLePred14
public import Proofs.CoreArithmetic.CoreArithmeticNs1028CoreArithmetic1476
public import Proofs.CoreArithmetic.CoreArithmeticNs1028SumLe506

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter.CoreArithmeticNs1028

theorem log_exists_lem_50 (hH : IsExpGaloisExistsPred) (c' : ℕ) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422),
    ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ IsMatrixLinearNePred4 : ℝ, 1 ≤ IsMatrixLinearNePred4 → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∃ (sc' : CoreArithmeticNs3364) (g' : CoreArithmeticNs2422) (k : Fin (m + 1) → ℕ),
      ConvexMeasureNs1330 c' sc' g' ∧ sc'.ω = sc.ω ∧ sc'.T = sc.T ∧ sc'.G = sc.G ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧
      4 * IsMatrixLinearNePred4 * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n ∧ g'.β = 10 * ϖ ∧
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) ∧ Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) ∧
      (∀ i, sc'.n ≤ k i) ∧ ConvexMeasureNs1216 ((g'.β * sc'.T) ^ c') (fun i => 2 ^ k i) ∧
      (∀ i, IsMatrixLinearNePred4 * (g'.β * sc'.T) ^ c' ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c' * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) ∧
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.absDef_114 j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) ∧
      Nonempty (∀ i, w.ConvexMeasureNs1206 sc' (2 ^ k i) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)))) := by
  obtain ⟨cF, hF⟩ := AnalyticZeroFree.exp_le_lem_168 hH
  refine ⟨0, 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)), ?_⟩
  have hX1 : (c' + 22) * cF ≤ (c' + 22) * (cF + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hX2 : c' + 22 ≤ (c' + 22) * (cF + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h_eq_hyp_5226 : 1000 * (2 * (3 + cF + 5 * c') + 3) ≤
      1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := Nat.le_add_right _ _
  have hcF : (c' + 21 + 1) * cF ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    have : (c' + 21 + 1) * cF = (c' + 22) * cF := rfl
    omega
  have h_step_hyp_23346 : 40 * (c' + 22) ≤ 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) := by
    omega
  generalize 1000 * (2 * (3 + cF + 5 * c') + 3) + 40 * ((c' + 22) * (cF + 1)) = c at h_eq_hyp_5226 hcF h_step_hyp_23346 ⊢
  have h_lt_hyp_1630 : (c' + 20 + 1) * 20 ≤ c := by linarith only [h_step_hyp_23346]
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS IsMatrixLinearNePred4 hR1 h_step_hyp_46352
  obtain ⟨⟨⟨he, h_mem_hyp_2884⟩, -, h_le_hyp_7728, h_step_hyp_55652, hlo, hΛ, h_eq_hyp_3760, h_step_hyp_14172, h_mem_hyp_2592⟩, h_eq_hyp_6070, h_step_hyp_58986, h_step_hyp_17974⟩ := hE
  have h_le_hyp_13692 : 100 ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_le_hyp_13692
  have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have h_le_hyp_4388 : 100 ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith only [h_le_hyp_4388]
  have h_ne_zero_hyp_1696 : 0 < g.β := g.val_fld_5168
  have h_le_hyp_2086 : 100 ≤ g.β :=
    calc (100 : ℝ) ≤ sc.T := h_le_hyp_13692
      _ ≤ sc.T ^ c := le_self_pow₀ val_fld_5822 (by omega)
      _ ≤ g.β := h_step_hyp_55652
  have hP1 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left val_fld_2864.le (by linarith only [h_le_hyp_2086])
  have hP0 : 0 < g.β * sc.T := mul_pos h_ne_zero_hyp_1696 val_fld_2864
  obtain ⟨p, hp⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w) (by rw [sc.ω.artin_galois_eq_of_sum_lem_26]; norm_num)
  have h_le_hyp_11400 : sc.lo ≤ sc.Y := (sc.computable_exists_lem_38 p hp).1.trans (sc.computable_exists_lem_38 p hp).2
  have h_le_hyp_3136 : 1 ≤ sc.lo := (one_le_pow₀ (val_fld_5822.trans hP1)).trans hlo
  have h_le_hyp_11368 : 1 ≤ sc.Y := h_le_hyp_3136.trans h_le_hyp_11400
  have h_log_le_hyp_808 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
  have h_log_hyp_74 : Real.log sc.Y ≤ Θ := hS.log_le_fld_64
  have h_log_le_hyp_616 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg (val_fld_5822.trans hP1)
  have prop_fld_2202 : (c : ℝ) * Real.log (g.β * sc.T) ≤ Θ := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (pow_pos hP0 c) (hlo.trans h_le_hyp_11400)).trans h_log_hyp_74
  have hcR : (40 : ℝ) * ((c' : ℝ) + 22) ≤ c := by exact_mod_cast h_step_hyp_23346
  have h_log_le_hyp_894 : ((c' : ℝ) + 22) * Real.log (g.β * sc.T) ≤ Θ :=
    (mul_le_mul_of_nonneg_right (by linarith only [hcR, (Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_log_le_hyp_616).trans prop_fld_2202
  have h_log_height_hyp_12 : Real.log sc.T ≤ Real.log (g.β * sc.T) := Real.log_le_log val_fld_2864 hP1
  have h_log_le_hyp_1152 : 20 * Real.log sc.T ≤ Θ := by
    have : 20 * Real.log (g.β * sc.T) ≤ ((c' : ℝ) + 22) * Real.log (g.β * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith only [(Nat.cast_nonneg c' : (0 : ℝ) ≤ c')]) h_log_le_hyp_616
    linarith only [this, h_log_height_hyp_12, h_log_le_hyp_894]
  have hi₀ : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ val_fld_1420).trans hS.prop_fld_540
  have h_lt_hyp_1032 := g.val_fld_6058
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by positivity)
  have h_exp_le_hyp_136 : Real.exp (i₀ * g.η) ≤ sc.T :=
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hi₀ h_lt_hyp_1032.le)).trans h_le_hyp_7728
  set β' : ℝ := 10 * (ϖ : ℝ) with hβ'
  have h_step_hyp_55944 : β' = 4 * (g.β * Real.exp (i₀ * g.η)) := by rw [hβ', hS.val_fld_4342]; ring
  have h_le_hyp_8498 : 4 * g.β ≤ β' := by rw [h_step_hyp_55944]; nlinarith only [h_exp_le_hyp_80, h_ne_zero_hyp_1696]
  have h_le_hyp_5448 : β' ≤ 4 * g.β * sc.T := by rw [h_step_hyp_55944]; nlinarith only [h_exp_le_hyp_136, h_ne_zero_hyp_1696]
  have h_le_hyp_8058 : 0 < β' := by linarith only [h_le_hyp_8498, h_ne_zero_hyp_1696]
  have h_le_hyp_6270 : β'⁻¹ ≤ sc.τ := (inv_anti₀ h_ne_zero_hyp_1696 (by linarith only [h_le_hyp_8498, h_ne_zero_hyp_1696])).trans h_mem_hyp_2884
  let g' : CoreArithmeticNs2422 := coreArithmeticDef_1476 β' sc.T h_le_hyp_8058 h_le_hyp_13692
  have h_exp_hyp_62 : Real.exp (g'.K * g'.η) = 2 * (1 - 2 / sc.T) := exp_eq_lem_136 β' sc.T h_le_hyp_8058 h_le_hyp_13692
  have h_step_hyp_17472 : (g'.K : ℝ) ≤ sc.T := Nat.floor_le val_fld_2864.le
  have h_step_hyp_50432 : 0 < 2 / sc.T := div_pos two_pos val_fld_2864
  have h_exp_hyp_152 : Real.exp (g'.K * g'.η) ≤ sc.T := by rw [h_exp_hyp_62]; linarith only [h_step_hyp_50432, h_le_hyp_13692]
  have h_step_hyp_14068 : 0 < IsMatrixLinearNePred4 := by linarith only [hR1]
  have hX : 1 ≤ 4 * IsMatrixLinearNePred4 * sc.T ^ 20 := by
    have : 1 ≤ sc.T ^ 20 := one_le_pow₀ val_fld_5822
    nlinarith only [this, hR1]
  set n' := zmod_eq_of_measurable_lem (4 * IsMatrixLinearNePred4 * sc.T ^ 20) with h_step_hyp_59706
  have h_step_hyp_61776 : 1 ≤ n' := core_arithmetic_le_lem_5640 _
  have hsq : 100 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_4388 h_le_hyp_6660; linarith only [this]
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have hn' : (n' : ℝ) ≤ 2 * Θ ^ 2 := by
    have h := Real.log_le_log (by positivity) (core_arithmetic_ne_zero_lem_378 hX)
    rw [Real.log_pow, show 4 * (4 * IsMatrixLinearNePred4 * sc.T ^ 20) = 2 ^ 4 * IsMatrixLinearNePred4 * sc.T ^ 20 by ring,
      Real.log_mul (mul_pos (by norm_num) h_step_hyp_14068).ne' (pow_pos val_fld_2864 20).ne',
      Real.log_mul (by norm_num) h_step_hyp_14068.ne', Real.log_pow, Real.log_pow] at h
    push_cast at h
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 := Real.log_two_gt_d9
    have h_log_eq_hyp_10 := Real.log_two_lt_d9
    have h1 : (n' : ℝ) * 0.69 ≤ n' * Real.log 2 := mul_le_mul_of_nonneg_left (by linarith only [polynomial_rings_mem_of_mvpoly_poly_lem_170]) core_arithmetic_le_lem_1142
    linarith only [h, h1, h_log_eq_hyp_10, h_step_hyp_46352, h_log_le_hyp_1152, hsq, h_le_hyp_4388]
  have hB := sum_le_lem_506 (M := 3 + cF + 5 * c') (by linarith only [h_le_hyp_4388] : (2 : ℝ) ≤ Θ) h_eq_hyp_5226 hS.prop_fld_538
  push_cast at hB
  have h_le_hyp_14100 : (0 : ℝ) ≤ cF := Nat.cast_nonneg _
  have h_poly_hyp_90 : (0 : ℝ) ≤ c' := Nat.cast_nonneg _
  have h_le_hyp_13326 : 0 ≤ Θ ^ 3 := pow_nonneg h_le_hyp_6660 3
  have h_le_hyp_830 : 2 * Θ ^ 3 ≤ 2 * ((3 : ℝ) + cF + 5 * c') * Θ ^ 3 := by
    linarith only [mul_nonneg h_le_hyp_14100 h_le_hyp_13326, mul_nonneg h_poly_hyp_90 h_le_hyp_13326, h_le_hyp_13326]
  have h_step_hyp_26376 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_log_le_hyp_922 : (n' : ℝ) * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (n' : ℝ) * Real.log sc.Y ≤ 2 * Θ ^ 2 * Θ := mul_le_mul hn' h_log_hyp_74 h_log_le_hyp_808 (by positivity)
    linarith only [this, h_le_hyp_830, hB]
  have h_lt_hyp_1184 : 0 < sc.T ^ (c' + 20) := pow_pos val_fld_2864 _
  have h_step_hyp_58432 : sc.T ^ (c' + 20) ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_8486 : (sc.T ^ (c' + 20))⁻¹ ≤ 1 / sc.T := by
    rw [one_div]; exact inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by omega))
  have hτ_le : sc.τ ≤ ((sc.T ^ (c' + 20))⁻¹ / sc.T) ^ 4 :=
    sc.prop_fld_2020.trans (pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le)
      (div_le_div_of_nonneg_right (he.trans (inv_anti₀ h_lt_hyp_1184 h_step_hyp_58432)) val_fld_2864.le) 4)
  have val_fld_2938 : 1 ≤ sc.G := val_fld_5822.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith only [val_fld_2938]
  have h_le_hyp_14940 : (sc.G / (sc.T ^ (c' + 20))⁻¹) ^ 20 ≤ sc.ω.Λ := by
    rw [div_inv_eq_mul]
    calc (sc.G * sc.T ^ (c' + 20)) ^ 20 ≤ (sc.G * sc.G ^ (c' + 20)) ^ 20 :=
          pow_le_pow_left₀ (mul_nonneg h_ne_zero_hyp_1506.le h_lt_hyp_1184.le)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ val_fld_2864.le sc.polynomial_rings_le_lem_1844 _) h_ne_zero_hyp_1506.le) 20
      _ = sc.G ^ ((c' + 20 + 1) * 20) := by rw [← pow_succ', ← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ val_fld_2938 h_lt_hyp_1630
      _ ≤ sc.ω.Λ := h_step_hyp_58986
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := n', T := sc.T, e := (sc.T ^ (c' + 20))⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := h_step_hyp_61776, log_le_fld_60 := h_log_le_hyp_922.trans h_step_hyp_26376, artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846,
      polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844, polynomial_rings_lt_lem_40 := inv_pos.2 h_lt_hyp_1184, tot_deg_le_lem_36 := h_step_hyp_8486, core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244, prop_fld_2020 := hτ_le,
      prop_fld_1558 := h_le_hyp_14940 }
  have polynomial_rings_eq_lem_2762 : ∀ (d : ℕ) (T₁ : ℝ), sc.T ≤ T₁ → T₁ ^ d ≤ sc.T ^ c → (β' * T₁) ^ d ≤ (g.β * sc.T) ^ c →
      ArtinGaloisNs1314 d sc' g' T₁ := by
    intro d T₁ h_le_hyp_3586 h_step_hyp_26526 h_eq_hyp_6626
    have h_lt_hyp_1774 : 0 < T₁ := by linarith only [h_le_hyp_3586, val_fld_2864]
    refine ⟨h_step_hyp_17472.trans h_le_hyp_3586, h_exp_hyp_152.trans h_le_hyp_3586, h_step_hyp_26526.trans (h_step_hyp_55652.trans (show g.β ≤ β' by linarith only [h_le_hyp_8498, h_ne_zero_hyp_1696])),
      h_eq_hyp_6626.trans hlo, h_eq_hyp_6626.trans hΛ, h_eq_hyp_3760, fun q hq => ⟨(h_step_hyp_14172 q hq).1, (h_step_hyp_14172 q hq).2.trans ?_⟩, h_mem_hyp_2592⟩
    exact mul_le_mul_of_nonneg_left (by linarith only [inv_anti₀ (pow_pos h_lt_hyp_1774 d) h_step_hyp_26526]) (Nat.cast_nonneg _)
  have h_le_hyp_6026 : β' * sc.T ≤ (g.β * sc.T) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_le_hyp_5448 val_fld_2864.le
    have h4 : 4 * (g.β * sc.T ^ 2) ≤ g.β * (g.β * sc.T ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith only [h_le_hyp_2086]) (mul_nonneg h_ne_zero_hyp_1696.le (sq_nonneg _))
    linarith only [h1, h4]
  have h_le_hyp_8400 : (β' * sc.T) ^ c' ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T) ^ c' ≤ ((g.β * sc.T) ^ 2) ^ c' :=
          pow_le_pow_left₀ (mul_pos h_le_hyp_8058 val_fld_2864).le h_le_hyp_6026 c'
      _ = (g.β * sc.T) ^ (2 * c') := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (val_fld_5822.trans hP1) (by omega)
  have h_le_hyp_5808 : (sc.T ^ (c' + 20))⁻¹ ≤ sc.T ^ (-20 : ℝ) := by
    rw [Real.rpow_neg val_fld_2864.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have h_le_hyp_8786 : ConvexMeasureNs1330 c' sc' g' :=
    ⟨⟨⟨inv_anti₀ (pow_pos val_fld_2864 _) (pow_le_pow_right₀ val_fld_5822 (by omega)), h_le_hyp_6270⟩,
      polynomial_rings_eq_lem_2762 c' sc.T le_rfl (pow_le_pow_right₀ val_fld_5822 (by omega)) h_le_hyp_8400⟩,
      h_le_hyp_8400.trans h_eq_hyp_6070, (pow_le_pow_right₀ val_fld_2938 (by omega)).trans h_step_hyp_58986, ⟨h_step_hyp_17974.1, h_log_le_hyp_922, h_le_hyp_5808⟩⟩
  have h_le_hyp_7956 : 1 ≤ β' * sc.T := one_le_mul_of_one_le_of_one_le (by linarith only [h_le_hyp_8498, h_le_hyp_2086]) val_fld_5822
  have hTT' : sc.T ≤ sc.T ^ (c' + 20) := le_self_pow₀ val_fld_5822 (by omega)
  set Q : ℝ := (g.β * sc.T) ^ (c' + 21 + 1) with h_step_hyp_55996
  have h_step_hyp_9322 : 1 ≤ Q := one_le_pow₀ (val_fld_5822.trans hP1)
  have h_step_hyp_43208 : β' * sc.T ^ (c' + 20) ≤ Q := by
    have e2 : 4 * sc.T ^ (c' + 21) ≤ sc.T ^ (c' + 21 + 1) := by
      rw [pow_succ sc.T (c' + 21)]; nlinarith only [pow_pos val_fld_2864 (c' + 21), h_le_hyp_13692]
    have h_lt_hyp_1854 : g.β ≤ g.β ^ (c' + 21 + 1) := le_self_pow₀ (by linarith only [h_le_hyp_2086]) (by omega)
    calc β' * sc.T ^ (c' + 20) ≤ (4 * g.β * sc.T) * sc.T ^ (c' + 20) :=
          mul_le_mul_of_nonneg_right h_le_hyp_5448 h_lt_hyp_1184.le
      _ = g.β * (4 * sc.T ^ (c' + 21)) := by ring
      _ ≤ g.β ^ (c' + 21 + 1) * sc.T ^ (c' + 21 + 1) :=
          mul_le_mul h_lt_hyp_1854 e2 (mul_nonneg (by norm_num) (pow_pos val_fld_2864 _).le) (pow_pos h_ne_zero_hyp_1696 _).le
      _ = Q := by rw [h_step_hyp_55996, mul_pow]
  have h_le_hyp_11856 : β' * sc.T ≤ Q := (mul_le_mul_of_nonneg_left hTT' h_le_hyp_8058.le).trans h_step_hyp_43208
  have h_closed_hyp_40 : (sc.T ^ (c' + 20)) ^ cF ≤ sc.T ^ c := by
    rw [← pow_mul]; exact pow_le_pow_right₀ val_fld_5822 (le_trans (Nat.mul_le_mul_right cF (by omega)) hcF)
  have h_le_hyp_6774 : (β' * sc.T ^ (c' + 20)) ^ cF ≤ (g.β * sc.T) ^ c := by
    calc (β' * sc.T ^ (c' + 20)) ^ cF ≤ Q ^ cF := pow_le_pow_left₀ (mul_pos h_le_hyp_8058 h_lt_hyp_1184).le h_step_hyp_43208 cF
      _ = (g.β * sc.T) ^ ((c' + 21 + 1) * cF) := by rw [h_step_hyp_55996, ← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ (val_fld_5822.trans hP1) hcF
  set K0 : ℝ := (β' * sc.T) ^ c' with h_step_hyp_60462
  have h_le_hyp_7706 : 1 ≤ K0 := one_le_pow₀ h_le_hyp_7956
  set E : ℕ := cF + c' * (n' + 2) with h_step_hyp_46612
  have h_step_hyp_32994 : 1 ≤ sc.Y ^ n' := one_le_pow₀ h_le_hyp_11368
  have h_mem_hyp_1982 : 1 ≤ Q ^ E := one_le_pow₀ h_step_hyp_9322
  set A : ℝ := IsMatrixLinearNePred4 * sc.Y ^ n' * Q ^ E with h_step_hyp_60346
  have hA1 : 1 ≤ A :=
    calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
      _ ≤ A := mul_le_mul (mul_le_mul hR1 h_step_hyp_32994 zero_le_one h_step_hyp_14068.le) h_mem_hyp_1982 zero_le_one
          (mul_nonneg h_step_hyp_14068.le (by linarith only [h_step_hyp_32994]))
  have h_ne_zero_hyp_1368 : 0 < A := by linarith only [hA1]
  have h_eq_hyp_134 : ∀ x : ℝ, ∀ e : ℕ, 0 ≤ x → x ≤ Q → e ≤ E → x ^ e ≤ Q ^ E := fun x e hx hxQ he =>
    (pow_le_pow_left₀ hx hxQ e).trans (pow_le_pow_right₀ h_step_hyp_9322 he)
  have h_step_hyp_34450 : ∀ y : ℝ, y ≤ Q ^ E → sc.Y ^ n' * y ≤ A := fun y hy => by
    calc sc.Y ^ n' * y ≤ sc.Y ^ n' * Q ^ E := mul_le_mul_of_nonneg_left hy (by linarith only [h_step_hyp_32994])
      _ ≤ IsMatrixLinearNePred4 * (sc.Y ^ n' * Q ^ E) := le_mul_of_one_le_left (mul_nonneg (by linarith only [h_step_hyp_32994]) (by linarith only [h_mem_hyp_1982])) hR1
      _ = A := by rw [h_step_hyp_60346, mul_assoc]
  set b : ℕ := n' + ⌈Real.logb 2 A⌉₊ with h_step_hyp_54758
  have h_le_hyp_7526 : A ≤ 2 ^ b := by
    have h := log_le_lem_890 h_ne_zero_hyp_1368 0
    simp only [pow_zero, one_mul, IsLogLePred14, mul_zero, zero_add] at h
    exact h.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _))
  let k : Fin (m + 1) → ℕ := fun i => b + (m - (i : ℕ)) * IsLogLePred14 K0 m
  have h_le_hyp_774 : ∀ i, (2 : ℝ) ^ b ≤ 2 ^ k i := fun i => pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
  have h_eq_hyp_32 : ∀ i, IsMatrixLinearNePred4 * (β' * sc.T) ^ c' ≤ (2 : ℝ) ^ k i := fun i => by
    have h1 : (β' * sc.T) ^ c' ≤ sc.Y ^ n' * Q ^ E :=
      (h_eq_hyp_134 _ _ (mul_pos h_le_hyp_8058 val_fld_2864).le h_le_hyp_11856 ((Nat.le_mul_of_pos_right c' (by omega)).trans (Nat.le_add_left _ _))).trans
        (le_mul_of_one_le_left (by linarith only [h_mem_hyp_1982]) h_step_hyp_32994)
    calc IsMatrixLinearNePred4 * (β' * sc.T) ^ c' ≤ IsMatrixLinearNePred4 * (sc.Y ^ n' * Q ^ E) := mul_le_mul_of_nonneg_left h1 h_step_hyp_14068.le
      _ = A := by rw [h_step_hyp_60346, mul_assoc]
      _ ≤ _ := h_le_hyp_7526.trans (h_le_hyp_774 i)
  have h_step_hyp_48100 : ∀ i, sc.Y ^ n' * (β' * sc.T) ^ (c' * (n' + 1)) ≤ (2 : ℝ) ^ k i := fun i =>
    (h_step_hyp_34450 _ (h_eq_hyp_134 _ _ (mul_pos h_le_hyp_8058 val_fld_2864).le h_le_hyp_11856
      ((Nat.mul_le_mul_left c' (by omega : n' + 1 ≤ n' + 2)).trans (Nat.le_add_left _ _)))).trans (h_le_hyp_7526.trans (h_le_hyp_774 i))
  have h_step_hyp_20426 : ∀ i, sc.Y ^ n' * (β' * sc.T ^ (c' + 20)) ^ cF ≤ (2 : ℝ) ^ k i := fun i =>
    (h_step_hyp_34450 _ (h_eq_hyp_134 _ _ (mul_pos h_le_hyp_8058 h_lt_hyp_1184).le h_step_hyp_43208 (Nat.le_add_right _ _))).trans (h_le_hyp_7526.trans (h_le_hyp_774 i))
  have h_log_hyp_64 : Real.log Q ≤ Θ := by
    have : Real.log Q = ((c' : ℝ) + 22) * Real.log (g.β * sc.T) := by
      rw [h_step_hyp_55996, Real.log_pow]; push_cast; ring
    rw [this]; exact h_log_le_hyp_894
  have h_log_le_hyp_1004 : Real.log A ≤ Θ ^ 2 + n' * Θ + E * Θ := by
    have e : Real.log A = Real.log IsMatrixLinearNePred4 + n' * Real.log sc.Y + E * Real.log Q := by
      rw [h_step_hyp_60346, Real.log_mul (mul_pos h_step_hyp_14068 (pow_pos (by linarith only [h_le_hyp_11368]) n')).ne' (pow_pos (by linarith only [h_step_hyp_9322]) E).ne',
        Real.log_mul h_step_hyp_14068.ne' (pow_pos (by linarith only [h_le_hyp_11368]) n').ne', Real.log_pow, Real.log_pow]
    rw [e]
    have h1 : (n' : ℝ) * Real.log sc.Y ≤ n' * Θ := mul_le_mul_of_nonneg_left h_log_hyp_74 core_arithmetic_le_lem_1142
    have h2 : (E : ℝ) * Real.log Q ≤ E * Θ := mul_le_mul_of_nonneg_left h_log_hyp_64 (Nat.cast_nonneg _)
    linarith only [h_step_hyp_46352, h1, h2]
  have h_log_hyp_524 : Real.log K0 ≤ c' * Θ := by
    rw [h_step_hyp_60462, Real.log_pow]
    exact mul_le_mul_of_nonneg_left ((Real.log_le_log (mul_pos h_le_hyp_8058 val_fld_2864) h_le_hyp_11856).trans h_log_hyp_64) h_poly_hyp_90
  have hm : (m : ℝ) ≤ Θ := by
    have : (m : ℝ) ≤ r := by exact_mod_cast hS.prop_fld_800
    linarith only [this, hS.r_le]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have h_closed_hyp_24 : (E : ℝ) = cF + c' * (n' + 2) := by rw [h_step_hyp_46612]; push_cast; ring
  have h_le_hyp_2042 : 100 * Θ ^ 2 ≤ Θ ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_4388 (sq_nonneg Θ); linarith only [this]
  have h_le_hyp_13918 : Θ ≤ Θ ^ 3 := by linarith only [hsq, h_le_hyp_2042, h_le_hyp_4388]
  have h_le_hyp_8490 : Θ ^ 2 ≤ Θ ^ 3 := by linarith only [hsq, h_le_hyp_2042, h_le_hyp_4388]
  have h_log_le_hyp_1096 : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i
    have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h_log_lt_hyp_20 : Real.log 2 < 1 := by linarith only [Real.log_two_lt_d9]
    have hceil : ∀ x : ℝ, 1 ≤ x → (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ Real.log x + Real.log 2 := by
      intro x hx
      have h := (Nat.ceil_lt_add_one (Real.logb_nonneg (b := 2) (by norm_num) hx)).le
      calc (⌈Real.logb 2 x⌉₊ : ℝ) * Real.log 2 ≤ (Real.logb 2 x + 1) * Real.log 2 :=
            mul_le_mul_of_nonneg_right h polynomial_rings_mem_of_mvpoly_poly_lem_170.le
        _ = Real.log x + Real.log 2 := by rw [Real.logb, add_mul, div_mul_cancel₀ _ polynomial_rings_mem_of_mvpoly_poly_lem_170.ne', one_mul]
    rw [Real.log_pow]
    have hki : (k i : ℝ) ≤ b + m * IsLogLePred14 K0 m := by
      have : k i ≤ b + m * IsLogLePred14 K0 m := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
      exact_mod_cast this
    have hb : (b : ℝ) * Real.log 2 ≤ n' + Real.log A + 1 := by
      have h1 := hceil A hA1
      have h2 : (n' : ℝ) * Real.log 2 ≤ n' := mul_le_of_le_one_right core_arithmetic_le_lem_1142 h_log_lt_hyp_20.le
      rw [h_step_hyp_54758]; push_cast; linarith only [h1, h2, h_log_lt_hyp_20]
    have hd : (IsLogLePred14 K0 m : ℝ) * Real.log 2 ≤ 4 * m + c' * Θ + 1 := by
      have h1 := hceil K0 h_le_hyp_7706
      have h2 : (4 * m : ℝ) * Real.log 2 ≤ 4 * m := mul_le_of_le_one_right (by positivity) h_log_lt_hyp_20.le
      simp only [IsLogLePred14]; push_cast; linarith only [h1, h2, h_log_lt_hyp_20, h_log_hyp_524]
    have abs_exists_lem_270 : (k i : ℝ) * Real.log 2 ≤ (b : ℝ) * Real.log 2 + m * ((IsLogLePred14 K0 m : ℝ) * Real.log 2) := by
      linarith only [mul_le_mul_of_nonneg_right hki polynomial_rings_mem_of_mvpoly_poly_lem_170.le]
    have h_finrank_le_hyp_74 : (m : ℝ) * ((IsLogLePred14 K0 m : ℝ) * Real.log 2) ≤ m * (4 * m + c' * Θ + 1) :=
      mul_le_mul_of_nonneg_left hd hm0
    have p1 : (n' : ℝ) * Θ ≤ 2 * Θ ^ 3 := by linarith only [mul_le_mul_of_nonneg_right hn' h_le_hyp_6660]
    have p2 : (c' : ℝ) * ((n' : ℝ) * Θ) ≤ c' * (2 * Θ ^ 3) := mul_le_mul_of_nonneg_left p1 h_poly_hyp_90
    have core_arithmetic_ne_zero_lem_70 : (m : ℝ) * (4 * m + c' * Θ + 1) ≤ Θ * (4 * Θ + c' * Θ + 1) :=
      mul_le_mul hm (by linarith only [hm]) (by linarith only [mul_nonneg h_poly_hyp_90 h_le_hyp_6660, hm0]) h_le_hyp_6660
    have matrix_linear_le_lem_512 : (cF : ℝ) * Θ ≤ cF * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_13918 h_le_hyp_14100
    have core_arithmetic_iff_lem_736 : (c' : ℝ) * Θ ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_13918 h_poly_hyp_90
    have matrix_linear_eq_lem_10522 : (c' : ℝ) * Θ ^ 2 ≤ c' * Θ ^ 3 := mul_le_mul_of_nonneg_left h_le_hyp_8490 h_poly_hyp_90
    rw [h_closed_hyp_24] at h_log_le_hyp_1004
    have h_eq_hyp_1326 : (k i : ℝ) * Real.log 2 ≤ (3 + cF + 5 * c') * Θ ^ 3 := by
      linarith only [abs_exists_lem_270, hb, h_finrank_le_hyp_74, h_log_le_hyp_1004, hn', p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522, h_le_hyp_2042, hsq, h_le_hyp_4388]
    linarith only [h_eq_hyp_1326, hB]
  have h_mem_hyp_1220 : sc.τ ≤ ((sc.T ^ (c' + 20)) ^ cF)⁻¹ := by
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]; linarith only [sc.tot_deg_le_lem_36, (div_le_one val_fld_2864).mpr val_fld_5822, val_fld_5822]
    have h_step_hyp_1286 : sc.τ ≤ sc.e :=
      sc.prop_fld_2020.trans ((pow_le_of_le_one h0 h1 (by norm_num)).trans (div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822))
    exact h_step_hyp_1286.trans (he.trans (inv_anti₀ (pow_pos h_lt_hyp_1184 _) h_closed_hyp_40))
  have h_step_hyp_43328 : ∀ i, (2 : ℝ) ^ k i ≤ Real.exp sc.T := fun i => by
    rw [← Real.exp_log (pow_pos two_pos (k i))]
    exact Real.exp_le_exp.mpr ((h_log_le_hyp_1096 i).trans (by linarith only [h_step_hyp_26376, Real.rpow_nonneg val_fld_2864.le (1 / 1000 : ℝ)]))
  have h_le_hyp_2188 : ArtinGaloisNs1314 cF sc' g' (sc.T ^ (c' + 20)) := polynomial_rings_eq_lem_2762 cF _ hTT' h_closed_hyp_40 h_le_hyp_6774
  have h23 : 2 / sc.T ≤ 3 / sc.T := div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
  have h12 : 1 / sc.T ≤ 2 / sc.T := div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
  refine ⟨sc', g', k, h_le_hyp_8786, rfl, rfl, rfl, rfl, rfl, core_arithmetic_le_lem_4862 _, rfl, ?_, ?_,
    fun i => (Nat.le_add_right n' _).trans (Nat.le_add_right b _), combinatorics_graph_eq_lem_2728 h_le_hyp_7706 m b, h_eq_hyp_32, h_step_hyp_48100, h_log_le_hyp_1096,
    exp_sum_mem_lem_4 g', ?_⟩
  · rw [h_exp_hyp_62]; linarith only [h23]
  · rw [h_exp_hyp_62]; linarith only [h12]
  · exact ⟨fun i => (hF w sc' g' (sc.T ^ (c' + 20)) hTT' le_rfl h_le_hyp_2188 (h_le_hyp_6774.trans h_eq_hyp_6070) h_mem_hyp_1220 h_le_hyp_6270 _ (2 ^ k i)
      (core_arithmetic_eq_lem_19918 sc'.n g'.β (g'.β * Real.exp (g'.K * g'.η))) (exp_eq_lem_14 g' _)
      (core_arithmetic_le_lem_4470 _ _ _) (by push_cast; exact h_step_hyp_20426 i) (by push_cast; exact h_step_hyp_43328 i)).some⟩

end ArtinDedekindLSeries.Filter
