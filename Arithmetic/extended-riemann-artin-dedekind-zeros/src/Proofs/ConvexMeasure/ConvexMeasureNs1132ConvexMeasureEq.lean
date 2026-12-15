module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20
public import Proofs.ConvexMeasure.AnalyticZeroFreeMeasurableExpEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1132

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_lem_4820 {Γ : Type} [Fintype Γ] (u v : ConvexMeasureNs1988 w Γ) (X X' : towerBound → Γ) (hX : MatrixLinearNs1134 X) (hX' : MatrixLinearNs1134 X') :
    tensorLiouvilleDef_126 (u.Y X) (v.Y X) = tensorLiouvilleDef_126 (u.Y X') (v.Y X') := by
  have h1 := convex_measure_le_lem_3988 (u.Y X) (v.Y X)
  have h2 := convex_measure_le_lem_3988 (u.Y X') (v.Y X')
  have e1 := PolynomialRingsNs52.matrix_linear_eq_lem_6050 u X X' hX hX'
  have e2 := PolynomialRingsNs52.matrix_linear_eq_lem_6050 v X X' hX hX'
  have matrix_linear_eq_lem_9940 : norm_integral_eq_of_measurable_lem (u.Y X ⊞₂ v.Y X) = norm_integral_eq_of_measurable_lem (u.Y X' ⊞₂ v.Y X') := PolynomialRingsNs52.matrix_linear_eq_lem_6050 (ConvexMeasureNs1988.convexMeasureDef_800 u v) X X' hX hX'
  rw [e1, e2, matrix_linear_eq_lem_9940] at h1
  linarith

theorem convex_measure_le_lem_364 {g : CoreArithmeticNs2422} {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) (j i' : ℕ) {μ : ℝ} (hμ : μ ∈ g.absDef_114 i') :
    IsSumZmodLePred g i₀ kl val_fld_1420 α j μ = if i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420) ∧
      ((i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m)) then 1 else 0 := by
  unfold IsSumZmodLePred
  rw [Finset.sum_congr rfl (g := fun i => if i' = i then
      (if (i₀ ≤ i ∧ (α.2 : ℕ) + j < m) ∨ (i < i₀ ∧ j < m) then (1 : ℝ≥0) else 0) else 0)]
  · rw [Finset.sum_ite_eq]
    by_cases h1 : i' ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420) <;>
      by_cases h2 : (i₀ ≤ i' ∧ (α.2 : ℕ) + j < m) ∨ (i' < i₀ ∧ j < m) <;> simp [h1, h2]
  · intro i _
    by_cases hi : i' = i
    · subst hi
      simp [Set.indicator_of_mem hμ]
    · have hn : μ ∉ g.absDef_114 i := fun h => Set.disjoint_left.1 (g.disjoint_le_lem_14 hi) hμ h
      simp [hi, Set.indicator_of_notMem hn]

theorem convex_measure_le_lem_3580 {g : CoreArithmeticNs2422} {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) (j : ℕ) (μ : ℝ) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α j μ ≤ 1 := by
  by_cases hμ : ∃ i', μ ∈ g.absDef_114 i'
  · obtain ⟨i', h⟩ := hμ
    rw [convex_measure_le_lem_364 i₀ kl val_fld_1420 α j i' h]
    split_ifs <;> simp
  · push_neg at hμ
    have h0 : IsSumZmodLePred g i₀ kl val_fld_1420 α j μ = 0 := by
      unfold IsSumZmodLePred
      refine Finset.sum_eq_zero fun i _ => ?_
      split_ifs
      · exact Set.indicator_of_notMem (hμ i) _
      · rfl
    rw [h0]
    exact zero_le_one

theorem convex_measure_eq_zero_lem_690 {g : CoreArithmeticNs2422} {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) {j : ℕ} (hj : m ≤ j) (μ : ℝ) :
    IsSumZmodLePred g i₀ kl val_fld_1420 α j μ = 0 := by
  unfold IsSumZmodLePred
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg]
  omega

theorem measurable_prop_lem_6 {g : CoreArithmeticNs2422} {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (α : MatrixLinearNs1586 κ m) (j : ℕ) :
    Measurable (IsSumZmodLePred g i₀ kl val_fld_1420 α j) := by
  unfold IsSumZmodLePred
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite (MeasurableSet.const _) (measurable_const.indicator measurableSet_Ioc) measurable_const

def convexMeasureDef_244 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : CoreArithmeticNs2422 where
  β := g.β * Real.exp (((i₀ - kl : ℕ) : ℝ) * g.η)
  η := g.η
  K := kl + val_fld_1420
  val_fld_5168 := mul_pos g.val_fld_5168 (Real.exp_pos _)
  val_fld_6058 := g.val_fld_6058
  prop_fld_1322 := g.prop_fld_1322

theorem convex_measure_eq_lem_2086 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 i : ℕ) :
    (convexMeasureDef_244 g i₀ kl val_fld_1420).absDef_114 i = g.absDef_114 (i + (i₀ - kl)) := by
  unfold CoreArithmeticNs2422.absDef_114 convexMeasureDef_244
  dsimp only
  congr 1
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring
  · rw [mul_assoc, ← Real.exp_add]
    congr 2
    push_cast
    ring

theorem convex_measure_prop_lem_530 {g : CoreArithmeticNs2422} {κ m : ℕ} (i₀ kl val_fld_1420 : ℕ) (artin_galois_exists_lem_838 : kl ≤ i₀) (α : MatrixLinearNs1586 κ m) :
    (convexMeasureDef_244 g i₀ kl val_fld_1420).CoreArithmeticNs2604 (IsSumZmodLePred g i₀ kl val_fld_1420 α) := by
  refine ⟨fun j i _ μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · rw [convex_measure_eq_lem_2086] at hμ hμ'
    rw [convex_measure_le_lem_364 i₀ kl val_fld_1420 α j _ hμ, convex_measure_le_lem_364 i₀ kl val_fld_1420 α j _ hμ']
  · unfold IsSumZmodLePred
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · refine Set.indicator_of_notMem ?_ _
      have hi' := Finset.mem_Ico.1 hi
      have h := hμ (i - (i₀ - kl)) (by
        show i - (i₀ - kl) < kl + val_fld_1420
        omega)
      rwa [convex_measure_eq_lem_2086, Nat.sub_add_cancel (by omega)] at h
    · rfl

theorem convex_measure_le_of_log_lem {g : CoreArithmeticNs2422} {κ m n : ℕ} {i₀ kl val_fld_1420 : ℕ} {ε : ℝ} (α : MatrixLinearNs1586 κ m) (hmn : m ≤ n)
    (artin_galois_exists_lem_838 : kl ≤ i₀) (hε : 0 < ε) (prop_fld_734 : ε ≤ 1 / 10) (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / g.η⌉₊)
    (h_le_hyp_2592 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    sumIntegralDef n (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α) ≤ m * ε⁻¹ := by
  have matrix_linear_mem_lem_1702 : sumIntegralDef n (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α) =
      sumIntegralDef m (IsSumZmodLePred g i₀ kl val_fld_1420 α) (IsSumZmodLePred g i₀ kl val_fld_1420 α) := by
    unfold sumIntegralDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    simp [convex_measure_eq_zero_lem_690 i₀ kl val_fld_1420 α hj']
  rw [matrix_linear_mem_lem_1702]
  refine (convex_measure_le_of_measurable_lem_44 (convex_measure_prop_lem_530 i₀ kl val_fld_1420 artin_galois_exists_lem_838 α) (convex_measure_le_lem_3580 i₀ kl val_fld_1420 α)
    (measurable_prop_lem_6 i₀ kl val_fld_1420 α)).trans ?_
  have hη := g.val_fld_6058
  have h_le_hyp_6070 := g.prop_fld_1322
  have h_step_hyp_32868 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have h_ne_zero_hyp_608 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by linarith)
  have val_fld_1682 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [h_le_hyp_2592]
    exact Nat.ceil_lt_add_one (div_nonneg h_ne_zero_hyp_608 hη.le)
  have norm_le_lem_26 : (val_fld_1420 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_ne_hyp_194]
    exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_884 hη.le)
  have hK : ((convexMeasureDef_244 g i₀ kl val_fld_1420).K : ℝ) * (convexMeasureDef_244 g i₀ kl val_fld_1420).η ≤ ε⁻¹ := by
    show ((kl + val_fld_1420 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact mul_le_mul_of_nonneg_left hK hm0

theorem convex_measure_prop_lem_132 {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {C c : ℕ} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0} {i₀ kl val_fld_1420 : ℕ}
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hS : ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α))
    (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (hB : MatrixLinearNs1134 B) :
    norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ≤ Θ ^ 4 := by
  classical
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := hT
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := (ConvexMeasureNs1482.ConvexMeasureNs1524.small sc.T sc.e h_le_hyp_264 h_ideal_eq_hyp_18).1
  have hBc := (convex_measure_iff_lem_316 (E := fun α ω => B ω α)).1 hB
  have h_step_hyp_22870 : ∀ α, (J α).Y (fun o => B o α) ∈ absDef_476 w.A (fun o => B o α) :=
    fun α => ⟨(J α).fix _ (hBc.1 α), (J α).mean _ (hBc.1 α)⟩
  have P : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ^ 2 =
      ∑ α, norm_integral_eq_of_measurable_lem ((J α).Y fun o => B o α) ^ 2 := by
    rw [← convex_measure_eq_zero_lem_266]
    simp only [← convex_measure_eq_zero_lem_266]
    exact ConvexMeasureNs1482.ConvexMeasureNs1524.sum_eq_lem_1202 hBc.2 h_step_hyp_22870 h_step_hyp_22870
  have hΘ := hS.core_arithmetic_le_lem_686
  have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
  have hκ := hS.val_fld_5624
  have hmn : m ≤ sc.n := hS.prop_fld_800.trans hS.r_le_n
  have artin_galois_eq_lem_548 : ∀ α : MatrixLinearNs1586 κ m, norm_integral_eq_of_measurable_lem ((J α).Y fun o => B o α) ^ 2 ≤ Θ ^ 2 + 1 := by
    intro α
    have h1 := (abs_le.1 ((J α).abs_le_of_zmod_lem w (hBc.1 α))).2
    have h2 := convex_measure_le_of_log_lem (n := sc.n) α hmn hS.submodule_le_lem_178 hS.ε_pos hS.card_le_lem_534 hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212
    have h3 : (m : ℝ) * ε⁻¹ ≤ Θ ^ 2 := by
      rw [sq]
      exact mul_le_mul hm hS.prop_fld_1544 (inv_nonneg.2 hS.ε_pos.le) (by linarith)
    linarith
  have hsum : ∑ α : MatrixLinearNs1586 κ m, norm_integral_eq_of_measurable_lem ((J α).Y fun o => B o α) ^ 2 ≤ (κ * (m + 1) : ℝ) * (Θ ^ 2 + 1) := by
    refine (Finset.sum_le_sum fun α _ => artin_galois_eq_lem_548 α).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h_card_le_hyp_188 : (κ * (m + 1) : ℝ) ≤ Θ * (Θ + 1) :=
    mul_le_mul hκ (by linarith) (by positivity) (by linarith)
  have h_eq_hyp_6070 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ (Θ ^ 4) ^ 2 := by
    have a1 : Θ + 1 ≤ 2 * Θ := by linarith
    have a2 : Θ ^ 2 + 1 ≤ 2 * Θ ^ 2 := by nlinarith
    have a3 : Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := by
      have h_le_hyp_6660 : 0 ≤ Θ := by linarith
      gcongr
    have polynomial_rings_le_lem_1056 : (100 : ℝ) ^ 4 ≤ Θ ^ 4 := pow_le_pow_left₀ (by norm_num) hΘ 4
    have polynomial_rings_exists_lem_148 : 4 * Θ ^ 4 ≤ Θ ^ 4 * Θ ^ 4 := mul_le_mul_of_nonneg_right (by norm_num at polynomial_rings_le_lem_1056; linarith) (by positivity)
    calc Θ * (Θ + 1) * (Θ ^ 2 + 1) ≤ Θ * (2 * Θ) * (2 * Θ ^ 2) := a3
      _ = 4 * Θ ^ 4 := by ring
      _ ≤ Θ ^ 4 * Θ ^ 4 := polynomial_rings_exists_lem_148
      _ = (Θ ^ 4) ^ 2 := by ring
  have hsq : norm_integral_eq_of_measurable_lem ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B) ^ 2 ≤ (Θ ^ 4) ^ 2 := by
    rw [P]
    refine hsum.trans ((mul_le_mul_of_nonneg_right h_card_le_hyp_188 (by positivity)).trans h_eq_hyp_6070)
  have h0 := convex_measure_eq_zero_lem_728 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y B)
  have h4 : (0 : ℝ) ≤ Θ ^ 4 := by positivity
  nlinarith

theorem convex_measure_le_lem_4008 (sc : CoreArithmeticNs3364) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 2 * ConvexMeasureNs1482.tendstoDef sc 4 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := by
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h_step_hyp_12196 : (2 : ℝ) ^ (122 : ℕ) ≤ sc.T :=
    le_trans (le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 122)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 122 ≤ 5000))) hT
  have h2 : (2 : ℝ) ≤ sc.T ^ (2 / 243 : ℝ) := by
    have e : ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) = (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    have h3 : (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) (show (1 : ℝ) ≤ 122 * (2 / 243) by norm_num)
      simpa using this
    calc (2 : ℝ) ≤ (2 : ℝ) ^ ((122 : ℝ) * (2 / 243)) := h3
      _ = ((2 : ℝ) ^ (122 : ℕ)) ^ (2 / 243 : ℝ) := e.symm
      _ ≤ sc.T ^ (2 / 243 : ℝ) := Real.rpow_le_rpow (by positivity) h_step_hyp_12196 (by norm_num)
  have hsplit : ConvexMeasureNs1482.tendstoDef sc 5 = ConvexMeasureNs1482.tendstoDef sc 4 * sc.T ^ (2 / 243 : ℝ) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_add val_fld_2864]
    norm_num
  rw [hsplit]
  have h_lt_hyp_2108 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
    unfold ConvexMeasureNs1482.tendstoDef
    positivity
  nlinarith

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1132
